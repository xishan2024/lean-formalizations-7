module
public import Vienna08.LowRankLocalUnitaryTail
public import Vienna08.TiltedSingularReconstruction

@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped ComplexOrder Topology
namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

theorem lowRank_integrableOn_inverseTiltedSpeed_of_uniformCoercivity {ρ : Operator}
    (hρ : ρ.PosSemidef) {μ : ℝ} (hμ : 0 < μ)
    (Hμ : ∀ y ∈ initialTiltBall, ∀ t ≥ (1 : ℝ), ∀ v : Coord,
      μ*t*‖v‖^2 ≤ dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t) v) v) :
    IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  obtain ⟨q,hq,L,hL,hm⟩ := exists_finite_ppt_entropy_minimum hρ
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


theorem lowRank_integrableOn_inverseTiltedSpeed_of_localUnequalSchmidt
    (U V : LowRankQubitUnitary) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hne : a ≠ b) :
    let hρ := lowRank_unitaryConj_psd (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure_psd a b)
    IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  obtain ⟨μ,hμ,H⟩ := lowRank_Schmidt_coercivity ha hb hab hne
  exact lowRank_integrableOn_inverseTiltedSpeed_of_uniformCoercivity _
    (div_pos hμ (by norm_num)) (lowRank_localUnitary_coercivity_transfer U V
      (lowRankSchmidtPure_psd a b) hμ H)
theorem integrableOn_inverseTiltedVelocity_of_localUnequalSchmidt (U V : LowRankQubitUnitary) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hne : a ≠ b)
    (i : Fin 15) :
    let hρ := lowRank_unitaryConj_psd (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure_psd a b)
    IntegrableOn (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 0 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  let ρ := lowRankUnitaryConj (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure a b)
  let hρ : ρ.PosSemidef := lowRank_unitaryConj_psd (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure_psd a b)
  have he : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext x; simp
  rw [he,union_prod]
  apply IntegrableOn.union (integrableOn_inverseTiltedVelocity_originWindow hρ 1 i)
  have hf := lowRank_integrableOn_inverseTiltedSpeed_of_localUnequalSchmidt U V ha hb hab hne
  have hcont : ContinuousOn
      (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 1 ×ˢ initialTiltBall) := by
    intro z hz
    exact (continuousAt_inverseTiltedVelocity_coord hρ (zero_lt_one.trans hz.1)
      z.2 i).continuousWithinAt
  exact hf.mono' (hcont.aestronglyMeasurable
      (measurableSet_Ioi.prod initialTiltBall_compact.measurableSet))
    (Eventually.of_forall fun z => norm_le_pi_norm _ i)

theorem manuscriptWeight_separable_reconstruction_of_localUnequalSchmidt (U V : LowRankQubitUnitary) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hne : a ≠ b) :
    let ρ := lowRankUnitaryConj (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure a b)
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy ρ) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) /
        ((volume : Measure Coord) initialTiltBall).toReal = pauliCoordinates A i := by
  let ρ := lowRankUnitaryConj (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure a b)
  let hρ : ρ.PosSemidef := lowRank_unitaryConj_psd (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure_psd a b)
  obtain ⟨q,hq,hm,H⟩ := manuscriptWeight_reconstructs_of_integrable hρ
    (integrableOn_inverseTiltedVelocity_of_localUnequalSchmidt U V ha hb hab hne)
  obtain ⟨hs,hm'⟩ := operatorCrossEntropy_separable_min_of_chart hq hm
  refine ⟨affineState pauliBasis q,hs,hm',?_⟩
  intro i
  rw [pauliCoordinates_affinePauli, H i]
  have hn : ((volume : Measure Coord) initialTiltBall).toReal ≠ 0 :=
    (ENNReal.toReal_pos initialTiltBall_volume_pos.ne'
      (initialTiltBall_compact.measure_lt_top (μ := volume)).ne).ne'
  field_simp

#print axioms lowRank_integrableOn_inverseTiltedSpeed_of_localUnequalSchmidt
#print axioms manuscriptWeight_separable_reconstruction_of_localUnequalSchmidt
end Vienna08
