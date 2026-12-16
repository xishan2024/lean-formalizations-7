module
public import Vienna08.ManuscriptResults

@[expose] public section
open Matrix Set MeasureTheory Polynomial Differential Filter
open scoped ComplexOrder MatrixOrder Topology
namespace Vienna08
namespace Palomar

noncomputable def comparisonEntropy (u : ℝ) : ℝ :=
  (manuscriptRelativeEntropyOfEntanglement (simpleSpectrumFamily u)).toReal

theorem comparisonEntropy_eq {u : ℝ} (hu : SimpleParameter u) :
    comparisonEntropy u = simpleRelativeEntropyValue u := by
  obtain ⟨A, hA, hmin, hcost, _⟩ := simpleRelativeEntropyValue_is_separable_minimum hu
  have hp := simpleSpectrumFamily_positiveDefinite hu
  have hSelf : operatorCrossEntropy (simpleSpectrumFamily u) (simpleSpectrumFamily u) =
      ((-traceLog (simpleSpectrumFamily u) (simpleSpectrumFamily u) : ℝ) : EReal) := by
    unfold operatorCrossEntropy
    have hRec := affinePauli_reconstruct (hermitian_iff_matrix.mpr
      (positiveDefinite_iff_matrix.mp hp).isHermitian) (simpleSpectrumFamily_density hu).2
    have hq : pauliCoordinates (simpleSpectrumFamily u) ∈ positivePauliDomain := by
      change positiveDefinite (affineState pauliBasis (pauliCoordinates (simpleSpectrumFamily u)))
      rwa [hRec]
    rw [extendedEntropyObjective_strict (positiveSemidefinite_iff_matrix.mp
      (simpleSpectrumFamily_density hu).1) hq]
    simp only [entropyObjective, hRec]
  rw [comparisonEntropy, manuscriptRelativeEntropyOfEntanglement_eq_minimizer hA hmin,
    manuscriptRelativeEntropy, hcost, hSelf, EReal.toReal_coe]
  rw [← EReal.coe_sub, EReal.toReal_coe]
  simp [simpleRelativeEntropyValue, sub_eq_add_neg, add_comm]

theorem comparisonEntropy_germ_eq {u : ℝ} (hu : SimpleParameter u) :
    comparisonEntropy =ᶠ[𝓝 u] simpleRelativeEntropyValue := by
  have ho : IsOpen {v | SimpleParameter v} := isOpen_Ioo
  filter_upwards [ho.mem_nhds hu] with v hv
  exact comparisonEntropy_eq hv

theorem comparisonEntropy_analyticAt {u : ℝ} (hu : SimpleParameter u) :
    AnalyticAt ℝ comparisonEntropy u :=
  (simpleRelativeEntropyValue_analyticAt hu).congr (comparisonEntropy_germ_eq hu).symm

theorem comparisonEntropy_meromorphicGerm {u : ℝ} (hu : SimpleParameter u) :
    meromorphicGerm comparisonEntropy (comparisonEntropy_analyticAt hu).meromorphicAt =
      meromorphicGerm simpleRelativeEntropyValue (simpleRelativeEntropyValue_analyticAt hu).meromorphicAt :=
  (meromorphicGerm_eq_iff _ _).2 ((comparisonEntropy_germ_eq hu).filter_mono nhdsWithin_le_nhds)


theorem fixed_integral {ρ : Operator} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (∀ i : Fin 15, IntegrableOn (fun q => manuscriptWeight ρ q i) (strictDomain pauliBasis)) ∧
    isSeparable (manuscriptClosestSeparable ρ) ∧
    IsMinOn (operatorCrossEntropy ρ) {A : Operator | isSeparable A} (manuscriptClosestSeparable ρ) ∧
    manuscriptRelativeEntropyOfEntanglement ρ =
      manuscriptRelativeEntropy ρ (manuscriptClosestSeparable ρ) := by
  exact Vienna08.manuscriptTheoremOne hρ htr

theorem non_Liouvillian_entropy
    {a b : ℝ} (hab : a<b) (hS : ∀ u ∈ Ioo a b, SimpleParameter u) :
    ∃ u ∈ Ioo a b, ∃ _hu : SimpleParameter u, ∃ ha : AnalyticAt ℝ comparisonEntropy u,
      positiveDefinite (simpleSpectrumFamily u) ∧ (simpleSpectrumFamily u).trace=1 ∧
      StrictAnti (simpleInputEigenvalues u) ∧ (∀ k, 0<simpleInputEigenvalues u k) ∧
      (simpleSpectrumFamily u).charpoly =
        ∏ k : Fin 4, (Polynomial.X-Polynomial.C (simpleInputEigenvalues u k : ℂ)) ∧
      (∃ A : Operator, isSeparable A ∧
        IsMinOn (operatorCrossEntropy (simpleSpectrumFamily u)) {B : Operator | isSeparable B} A ∧
        comparisonEntropy u =
          traceLog (simpleSpectrumFamily u) (simpleSpectrumFamily u)-traceLog (simpleSpectrumFamily u) A) ∧
      ∀ G : IntermediateField ℂ (AlgebraicGermField u),
        ClosedMixedReach Differential.deriv (optimizerInputClosure u) G →
        optimizerAmbientMap u (meromorphicGerm comparisonEntropy ha.meromorphicAt) ∉ G := by
  obtain ⟨u, huI, hu, hpd, htr, hanti, hpos, hpoly, ⟨A, hA, hmin, hvalue⟩, hG⟩ :=
    manuscriptTheoremTwo_with_simpleSpectrum_and_minimum hab hS
  refine ⟨u, huI, hu, comparisonEntropy_analyticAt hu, hpd, htr, hanti, hpos, hpoly,
    ⟨A, hA, hmin, (comparisonEntropy_eq hu).trans hvalue⟩, ?_⟩
  intro G hreach
  rw [comparisonEntropy_meromorphicGerm hu]
  exact hG G hreach

end Palomar
end Vienna08

#print axioms Vienna08.Palomar.fixed_integral
#print axioms Vienna08.Palomar.non_Liouvillian_entropy
