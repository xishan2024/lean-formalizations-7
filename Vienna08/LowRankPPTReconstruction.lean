module
public import Vienna08.LowRankPPTTail
public import Vienna08.TiltedSingularReconstruction

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped ComplexOrder Topology

namespace Vienna08
set_option maxRecDepth 3000
set_option maxHeartbeats 700000

theorem integrableOn_inverseTiltedVelocity_of_PPT {ρ : Operator} (hPPT : isPPT ρ)
    (i : Fin 15) :
    let hρ := positiveSemidefinite_iff_matrix.mp hPPT.1.1
    IntegrableOn (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 0 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  let hρ := positiveSemidefinite_iff_matrix.mp hPPT.1.1
  have he : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext x; simp
  rw [he,union_prod]
  apply IntegrableOn.union (integrableOn_inverseTiltedVelocity_originWindow hρ 1 i)
  have hf := lowRank_integrableOn_inverseTiltedSpeed_tail_of_PPT hPPT
  have hcont : ContinuousOn
      (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 1 ×ˢ initialTiltBall) := by
    intro z hz
    exact (continuousAt_inverseTiltedVelocity_coord hρ (zero_lt_one.trans hz.1)
      z.2 i).continuousWithinAt
  exact hf.mono' (hcont.aestronglyMeasurable
      (measurableSet_Ioi.prod initialTiltBall_compact.measurableSet))
    (Eventually.of_forall fun z => norm_le_pi_norm _ i)

theorem manuscriptWeight_separable_reconstruction_of_PPT {ρ : Operator} (hPPT : isPPT ρ) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy ρ) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) /
        ((volume : Measure Coord) initialTiltBall).toReal = pauliCoordinates A i := by
  let hρ := positiveSemidefinite_iff_matrix.mp hPPT.1.1
  obtain ⟨q,hq,hm,H⟩ := manuscriptWeight_reconstructs_of_integrable hρ
    (integrableOn_inverseTiltedVelocity_of_PPT hPPT)
  obtain ⟨hs,hm'⟩ := operatorCrossEntropy_separable_min_of_chart hq hm
  refine ⟨affineState pauliBasis q,hs,hm',?_⟩
  intro i
  rw [pauliCoordinates_affinePauli, H i]
  have hn : ((volume : Measure Coord) initialTiltBall).toReal ≠ 0 :=
    (ENNReal.toReal_pos initialTiltBall_volume_pos.ne'
      (initialTiltBall_compact.measure_lt_top (μ := volume)).ne).ne'
  field_simp

#print axioms integrableOn_inverseTiltedVelocity_of_PPT
#print axioms manuscriptWeight_separable_reconstruction_of_PPT

end Vienna08
