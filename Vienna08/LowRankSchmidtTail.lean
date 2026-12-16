module
public import Vienna08.LowRankSchmidtCompact

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped Topology ComplexOrder

namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 900000

theorem lowRank_Schmidt_coercivity {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hne : a ≠ b) :
    let ρ := lowRankSchmidtPure a b
    let hρ := lowRankSchmidtPure_psd a b
    ∃ μ : ℝ, 0 < μ ∧ ∀ y ∈ initialTiltBall, ∀ t ≥ (1 : ℝ), ∀ v : Coord,
      μ * t * ‖v‖^2 ≤ dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t) v) v := by
  let ρ := lowRankSchmidtPure a b
  let hρ : ρ.PosSemidef := lowRankSchmidtPure_psd a b
  obtain ⟨μ,T,hμ,hT,H⟩ := lowRank_Schmidt_coercivity_eventually ha hb hab hne
  obtain ⟨a,ha,Ha⟩ := tiltedHessian_barrier_uniform_coercive hρ
  let k := min μ (a/T)
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hk : 0 < k := lt_min hμ (div_pos ha hTp)
  refine ⟨k,hk,?_⟩
  intro y hy t ht v
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  let M := tiltedHessianCLM ρ t (inverseTiltedPath hρ y t)
  change _ ≤ dot (M v) v
  by_cases hv : v = 0
  · simp [hv,dot]
  let w := ‖v‖⁻¹ • v
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have he : ‖v‖ • w = v := by
    simp only [w, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hl : k * t ≤ dot (M w) w := by
    by_cases hb : T ≤ t
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ht0).trans (H y hy t hb w hw)
    · have hq := (inverseTiltedPath_min hρ y t ht0).1
      have ha' := Ha t ht0 _ hq w
      rw [hw, one_pow, mul_one] at ha'
      have hkT : k * T ≤ a := (le_div_iff₀ hTp).1 (min_le_right _ _)
      exact ((mul_le_mul_of_nonneg_left (le_of_not_ge hb) hk.le).trans hkT).trans ha'
  have hscl : dot (M v) v = ‖v‖^2 * dot (M w) w := calc
    _ = dot (M (‖v‖ • w)) (‖v‖ • w) := by rw [he]
    _ = _ := by
      simp only [map_smul, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
  rw [hscl]
  exact (mul_le_mul_of_nonneg_right hl (sq_nonneg ‖v‖)).trans_eq (by ring)

theorem lowRank_integrableOn_inverseTiltedSpeed_tail_of_unequalSchmidt {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hne : a ≠ b) :
    let ρ := lowRankSchmidtPure a b
    let hρ := lowRankSchmidtPure_psd a b
    IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  let ρ := lowRankSchmidtPure a b
  let hρ : ρ.PosSemidef := lowRankSchmidtPure_psd a b
  obtain ⟨q,hq,L,hL,hm⟩ := exists_finite_ppt_entropy_minimum hρ
  obtain ⟨μ,hμ,Hμ⟩ := lowRank_Schmidt_coercivity ha hb hab hne
  let K := Ioi (1 : ℝ) ×ˢ initialTiltBall
  let m := (volume : Measure ℝ).restrict (Ioi 1)
  let n := (volume : Measure Coord).restrict initialTiltBall
  let V := fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖
  have hn : IsFiniteMeasure n := ⟨by
    simpa [n] using initialTiltBall_compact.measure_lt_top (μ := volume)⟩
  have hcont : ContinuousOn V K := by
    intro z hz
    have ht : 0 < z.1 := zero_lt_one.trans hz.1
    have H : ContinuousAt (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1) z := by
      apply continuousAt_pi.mpr
      intro i
      exact continuousAt_inverseTiltedVelocity_coord hρ ht z.2 i
    exact H.norm.continuousWithinAt
  have hVM : AEStronglyMeasurable V (m.prod n) := by
    dsimp only [m,n]
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod initialTiltBall_compact.measurableSet)
  have hV (y : Coord) (hy : y ∈ initialTiltBall) :
      Integrable (fun t => V (t,y)) m ∧ (∫ t, V (t,y) ∂m) ≤ 248/μ+1 := by
    let f := fun t => entropyObjective ρ (inverseTiltedPath hρ y t)
    let g := fun t => f t - L
    let d := fun t => deriv f t
    have hv : AEStronglyMeasurable (fun t => V (t,y)) m := by
      have hc : ContinuousOn (fun t => V (t,y)) (Ioi (1 : ℝ)) :=
        hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hy⟩)
      exact hc.aestronglyMeasurable measurableSet_Ioi
    refine speed_integrable_of_energy_gap (C := 248) (g := g) (d := d)
      (by norm_num) hμ hv ?_ ?_ ?_
    · intro t ht
      exact ((hasDerivAt_inverseTiltedEntropy hρ y (zero_lt_one.trans_le ht)).differentiableAt.hasDerivAt).sub_const L
    · intro t ht
      exact ⟨inverseTiltedPath_gap_nonneg hρ hL hm (zero_le_one.trans ht) y,
        inverseTiltedPath_gap_uniform hρ hq hL (zero_lt_one.trans_le ht) hy⟩
    · intro t ht
      refine ⟨norm_nonneg _,?_⟩
      have ht0 : 0 < t := zero_lt_one.trans_le ht
      have hq' := (inverseTiltedPath_min hρ y t ht0.le).1
      rw [show -d t = dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t)
            (deriv (inverseTiltedPath hρ y) t))
            (deriv (inverseTiltedPath hρ y) t) from
        neg_deriv_inverseTiltedEntropy_eq_energy hρ y ht0]
      exact Hμ y hy t ht _
  change Integrable V (((volume : Measure ℝ).prod (volume : Measure Coord)).restrict K)
  dsimp only [K]
  rw [← Measure.prod_restrict]
  change Integrable V (m.prod n)
  refine (integrable_prod_iff' hVM).2 ⟨?_,?_⟩
  · exact (ae_restrict_mem initialTiltBall_compact.measurableSet).mono fun y hy => (hV y hy).1
  · have hMeas := hVM.norm.prod_swap.integral_prod_right'
    refine (integrable_const (248/μ+1)).mono' hMeas ?_
    filter_upwards [ae_restrict_mem initialTiltBall_compact.measurableSet (μ := (volume : Measure Coord))] with y hy
    have hEq : (∫ t, ‖V (t,y)‖ ∂m) = ∫ t, V (t,y) ∂m := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => Real.norm_of_nonneg (norm_nonneg _)
    rw [hEq,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hV y hy).2


#print axioms lowRank_integrableOn_inverseTiltedSpeed_tail_of_unequalSchmidt
end Vienna08
