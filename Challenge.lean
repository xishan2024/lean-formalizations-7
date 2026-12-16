module
public import Vienna08.ManuscriptTheoremOneAssembly
public import Vienna08.SimpleEntropyObjectiveTower
public import Vienna08.ClosedMixedDifferentialTower
public import Vienna08.SimpleSpectrumInputEigenvalues
 
@[expose] public section
open Matrix Set MeasureTheory Polynomial Differential
open scoped ComplexOrder MatrixOrder
namespace Vienna08
namespace Palomar

theorem fixed_integral {ρ : Operator} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (∀ i : Fin 15, IntegrableOn (fun q => manuscriptWeight ρ q i) (strictDomain pauliBasis)) ∧
    isSeparable (manuscriptClosestSeparable ρ) ∧
    IsMinOn (operatorCrossEntropy ρ) {A : Operator | isSeparable A} (manuscriptClosestSeparable ρ) ∧
    manuscriptRelativeEntropyOfEntanglement ρ =
      manuscriptRelativeEntropy ρ (manuscriptClosestSeparable ρ) := by
  sorry

theorem non_Liouvillian_entropy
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
  sorry

end Palomar
end Vienna08
