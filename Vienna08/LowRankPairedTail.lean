module
public import Vienna08.LowRankPairedHessian
public import Vienna08.TiltedFullRankTail

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology ComplexOrder

namespace Vienna08
set_option maxRecDepth 2500
set_option maxHeartbeats 700000

theorem lowRank_integrableOn_inverseTiltedSpeed_tail_of_compactSpan
    {ρ : Operator} (hρ : ρ.PosSemidef) {K : Set Coord}
    (hK : IsCompact K) (hPPT : K ⊆ pptPauliDomain)
    (hspan : ∀ q ∈ K, ∀ u ∈ Icc (1/4 : ℝ) (3/8),
      3 ≤ (Matrix.fromCols (lowRankResolvent q u * ρ)
        (lowRankResolvent q (u+1/4) * ρ)).rank)
    (hpaths : ∀ y ∈ initialTiltBall, ∀ t ≥ (1 : ℝ), inverseTiltedPath hρ y t ∈ K) :
    IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  obtain ⟨q,hq,L,hL,hm⟩ := exists_finite_ppt_entropy_minimum hρ
  obtain ⟨μ,hμ,Hμ⟩ := lowRank_tiltedHessian_on_compact hρ hK hPPT hspan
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
      exact Hμ t ht0.le _ (hpaths y hy t ht) hq' _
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



end Vienna08
