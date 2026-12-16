module
public import Vienna08.ManuscriptTheoremOneAssembly
public import Vienna08.LowRankBellAllRankOne

@[expose] public section
open Matrix Set MeasureTheory
open scoped ComplexOrder MatrixOrder
namespace Vienna08

/-- Manuscript Theorem 1: equation (16) gives a closest separable state
for every two-qubit density operator, with absolutely integrable weights
and attainment of the relative entropy of entanglement. -/
theorem manuscriptTheoremOne {ρ : Operator} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (∀ i : Fin 15, IntegrableOn (fun q => manuscriptWeight ρ q i) (strictDomain pauliBasis)) ∧
    isSeparable (manuscriptClosestSeparable ρ) ∧
    IsMinOn (operatorCrossEntropy ρ) {A : Operator | isSeparable A} (manuscriptClosestSeparable ρ) ∧
    manuscriptRelativeEntropyOfEntanglement ρ =
      manuscriptRelativeEntropy ρ (manuscriptClosestSeparable ρ) :=
  manuscriptTheoremOne_of_rankOneVelocity
    (fun hS tr r i => integrableOn_inverseTiltedVelocity_of_rankOne hS tr r i) hρ htr

#print axioms manuscriptTheoremOne
end Vienna08
