module
public import Vienna08.LowRankBellEntropyHessian
public import Vienna08.TiltedSingularReconstruction
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped ComplexOrder Topology
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

/-- The precise missing decay estimate immediately implies actual Bell
product-L1 and the separable reconstruction theorem. -/
theorem lowRank_l1_of_uniform_inverse_sq_speed
    {ρ : Operator} (hρ : ρ.PosSemidef) {C T : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    (hd : ∀ y ∈ initialTiltBall, ∀ t > T,
      ‖deriv (inverseTiltedPath hρ y) t‖ ≤ C * (t⁻¹)^2)
    (i : Fin 15) :
    IntegrableOn
      (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 0 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  let m := (volume : Measure ℝ).restrict (Ioi T)
  let n := (volume : Measure Coord).restrict initialTiltBall
  let f := fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i
  have hfin : IsFiniteMeasure n := ⟨by
    simpa [n] using initialTiltBall_compact.measure_lt_top (μ := volume)⟩
  have hInt : Integrable (fun t : ℝ => C * (t⁻¹)^2) m := by
    have h := integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) hT
    apply h.const_mul C |>.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht
    change C * t ^ (-2:ℝ) = C * (t⁻¹)^2
    rw [Real.rpow_neg (hT.trans ht).le]
    norm_num [inv_pow]
  have hF : AEStronglyMeasurable f (m.prod n) := by
    dsimp only [m,n]
    rw [Measure.prod_restrict]
    have hc : ContinuousOn f (Ioi T ×ˢ initialTiltBall) :=
      fun p hp => (continuousAt_inverseTiltedVelocity_coord hρ (hT.trans hp.1)
        p.2 i).continuousWithinAt
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod initialTiltBall_compact.measurableSet)
  have hI : Integrable f (m.prod n) := by
    refine (hInt.comp_fst n).mono' hF ?_
    dsimp only [m,n]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod initialTiltBall_compact.measurableSet)
      (μ := (volume : Measure ℝ).prod (volume : Measure Coord))] with z hz
    exact (norm_le_pi_norm _ i).trans (hd z.2 hz.2 z.1 hz.1)
  have hTail : IntegrableOn f (Ioi T ×ˢ initialTiltBall)
      ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
    simpa [m,n,Measure.prod_restrict,IntegrableOn] using hI
  have he : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := by
    ext t
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro ht; by_cases h : t ≤ T
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr (lt_of_not_ge h)
    · exact fun h => h.elim And.left (hT.trans ·)
  change IntegrableOn f _ _
  rw [he,union_prod]
  exact (integrableOn_inverseTiltedVelocity_originWindow hρ T i).union hTail

theorem lowRankBell_l1_of_uniform_inverse_sq_speed
    {C T : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    (hd : ∀ y ∈ initialTiltBall, ∀ t > T,
      ‖deriv (inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) y) t‖ ≤ C * (t⁻¹)^2)
    (i : Fin 15) :
    IntegrableOn
      (fun z : ℝ × Coord => deriv (inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) z.2) z.1 i)
      (Ioi 0 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) :=
  lowRank_l1_of_uniform_inverse_sq_speed (lowRankSchmidtPure_psd (1/2) (1/2)) hC hT hd i

theorem lowRankBell_reconstruction_of_uniform_inverse_sq_speed
    {C T : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    (hd : ∀ y ∈ initialTiltBall, ∀ t > T,
      ‖deriv (inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) y) t‖ ≤ C * (t⁻¹)^2) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy lowRankBellInput) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight lowRankBellInput x i) /
        ((volume : Measure Coord) initialTiltBall).toReal = pauliCoordinates A i := by
  let hρ : lowRankBellInput.PosSemidef := lowRankSchmidtPure_psd (1/2) (1/2)
  obtain ⟨q,hq,hm,H⟩ := manuscriptWeight_reconstructs_of_integrable hρ
    (lowRankBell_l1_of_uniform_inverse_sq_speed hC hT hd)
  obtain ⟨hs,hm'⟩ := operatorCrossEntropy_separable_min_of_chart hq hm
  refine ⟨affineState pauliBasis q,hs,hm',?_⟩
  intro i
  rw [pauliCoordinates_affinePauli, H i]
  have hn : ((volume : Measure Coord) initialTiltBall).toReal ≠ 0 :=
    (ENNReal.toReal_pos initialTiltBall_volume_pos.ne'
      (initialTiltBall_compact.measure_lt_top (μ := volume)).ne).ne'
  field_simp

#print axioms lowRankBell_reconstruction_of_uniform_inverse_sq_speed
end Vienna08
