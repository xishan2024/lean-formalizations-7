module
public import Vienna08.ManuscriptTheoremOne
public import Vienna08.ManuscriptTheoremTwo
public import Vienna08.SimpleSpectrumInputEigenvalues

@[expose] public section
open Set Differential Polynomial Matrix
namespace Vienna08

/-- The obstructing family consists of positive two-qubit density
matrices with four distinct positive eigenvalues. Its objective is
the actual separable minimum, and it cannot be expressed on any
nonempty subinterval by the specified finite mixed tower. -/
theorem manuscriptTheoremTwo_with_simpleSpectrum_and_minimum
    {a b : ℝ} (hab : a<b) (hS : ∀ u ∈ Ioo a b, SimpleParameter u) :
    ∃ u ∈ Ioo a b, ∃ hu : SimpleParameter u,
      positiveDefinite (simpleSpectrumFamily u) ∧ (simpleSpectrumFamily u).trace=1 ∧
      StrictAnti (simpleInputEigenvalues u) ∧ (∀ k, 0<simpleInputEigenvalues u k) ∧
      (simpleSpectrumFamily u).charpoly =
        ∏ k : Fin 4, (Polynomial.X-Polynomial.C (simpleInputEigenvalues u k : ℂ)) ∧
      (∃ A : Operator, isSeparable A ∧
        IsMinOn (operatorCrossEntropy (simpleSpectrumFamily u)) {B : Operator | isSeparable B} A ∧
        simpleRelativeEntropyValue u =
          traceLog (simpleSpectrumFamily u) (simpleSpectrumFamily u)-traceLog (simpleSpectrumFamily u) A) ∧
      ∀ G : IntermediateField ℂ (AlgebraicGermField u),
        ClosedMixedReach Differential.deriv (optimizerInputClosure u) G →
        optimizerAmbientMap u (meromorphicGerm simpleRelativeEntropyValue
          (simpleRelativeEntropyValue_analyticAt hu).meromorphicAt) ∉ G := by
  obtain ⟨u,huI,hu,h⟩ := manuscriptTheoremTwo hab hS
  obtain ⟨A,hA,hM,_,hA'⟩ := simpleRelativeEntropyValue_is_separable_minimum hu
  exact ⟨u,huI,hu,simpleSpectrumFamily_positiveDefinite hu,(simpleSpectrumFamily_density hu).2,
    simpleInputEigenvalues_strictAnti hu,simpleInputEigenvalues_positive hu,
    simpleSpectrumFamily_charpoly u,⟨A,hA,hM,hA'⟩,h⟩

#print axioms manuscriptTheoremOne
#print axioms manuscriptTheoremTwo_with_simpleSpectrum_and_minimum
end Vienna08
