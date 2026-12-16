module

public import Vienna08.EntropyMinimizer
public import Vienna08.PauliCompleteness

@[expose] public section

open Matrix Set
open scoped ComplexOrder

namespace Vienna08

/-- The extended cross-entropy objective, expressed in operator rather than chart coordinates.
For density operators the omitted input entropy is independent of the candidate. -/
noncomputable def operatorCrossEntropy (ρ A : Operator) : EReal :=
  extendedEntropyObjective ρ (pauliCoordinates A)

theorem pauliCoordinates_affinePauli (q : Coord) :
    pauliCoordinates (affineState pauliBasis q) = q := by
  funext k
  unfold pauliCoordinates
  rw [coordinateReadout_affine]
  exact Complex.ofReal_re _

/-- Translate chart-space optimality over PPT operators to operator-space optimality
over all separable density operators. The upstream PPT-to-separable result is
needed for candidate feasibility, but not for the comparison inequality. -/
theorem operatorCrossEntropy_le_of_pptChartMin {ρ : Operator} {q : Coord}
    (hm : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q)
    {A : Operator} (hA : isSeparable A) :
    operatorCrossEntropy ρ (affineState pauliBasis q) ≤ operatorCrossEntropy ρ A := by
  have hp := separable_isPPT hA
  have hchart : affineState pauliBasis (pauliCoordinates A) = A :=
    affinePauli_reconstruct hp.1.1.1 hp.1.2
  have hc : pauliCoordinates A ∈ pptPauliDomain := by
    change isPPT (affineState pauliBasis (pauliCoordinates A))
    rw [hchart]
    exact hp
  unfold operatorCrossEntropy
  rw [pauliCoordinates_affinePauli]
  exact hm hc

end Vienna08
