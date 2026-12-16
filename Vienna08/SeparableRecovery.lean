module

public import Vienna08.SeparableMinimizer
public import Vienna08.PPTUpstreamBridge
public import Vienna08.TiltedAverageLimit

@[expose] public section

open Set Matrix MeasureTheory Filter
open scoped ComplexOrder Topology

namespace Vienna08

theorem operatorCrossEntropy_separable_min_of_chart {ρ : Operator} {q : Coord}
    (hq : q ∈ pptPauliDomain)
    (hm : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q) :
    affineState pauliBasis q ∈ {A : Operator | isSeparable A} ∧
      IsMinOn (operatorCrossEntropy ρ) {A : Operator | isSeparable A} (affineState pauliBasis q) :=
  ⟨isPPT_isSeparable hq, fun _ hA => operatorCrossEntropy_le_of_pptChartMin hm hA⟩

/-- Finite attainment on the actual separable set, including rank-deficient inputs. -/
theorem exists_finite_separable_crossEntropy_minimum {ρ : Operator} (hρ : ρ.PosSemidef) :
    ∃ A : Operator, isSeparable A ∧ ∃ L : ℝ,
      operatorCrossEntropy ρ A = (L : EReal) ∧
      IsMinOn (operatorCrossEntropy ρ) {S : Operator | isSeparable S} A := by
  obtain ⟨q, hq, L, hL, hm⟩ := exists_finite_ppt_entropy_minimum hρ
  obtain ⟨hAs, hAm⟩ := operatorCrossEntropy_separable_min_of_chart hq hm
  refine ⟨affineState pauliBasis q, hAs, L, ?_, hAm⟩
  unfold operatorCrossEntropy
  rwa [pauliCoordinates_affinePauli]

/-- The averaged inverse-gradient path tends in every coordinate to the chart of
a closest separable operator for full-rank input. This does not yet identify the limit
with the manuscript's time-integrated adjugate formula. -/
theorem inverseTiltedPath_normalized_separable_limit {ρ : Operator} (hρ : ρ.PosDef) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy ρ) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15,
        Tendsto (fun t : ℝ => (∫ y in initialTiltBall, inverseTiltedPath hρ.posSemidef y t i) /
          (volume initialTiltBall).toReal) atTop (𝓝 (pauliCoordinates A i)) := by
  obtain ⟨q, hq, hm, ht⟩ := inverseTiltedPath_normalized_coord_tendsto hρ
  obtain ⟨hAs, hAm⟩ := operatorCrossEntropy_separable_min_of_chart hq hm
  refine ⟨affineState pauliBasis q, hAs, hAm, ?_⟩
  rw [pauliCoordinates_affinePauli]
  exact ht

end Vienna08
