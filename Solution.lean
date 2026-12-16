module
public import Vienna08.ManuscriptResults

public import Vienna08.ComparatorStatement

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


end Palomar
end Vienna08

open Matrix Set MeasureTheory Polynomial Differential
open scoped ComplexOrder MatrixOrder
namespace Vienna08Statement

/-- The standalone statement and the proof development use the same three
extension steps. Transfer reachability by induction on the finite tower. -/
theorem closedMixedReach_iff_original {E : Type*} [Field E] [Algebra ℂ E]
    {D : Derivation ℤ E E} {F G : IntermediateField ℂ E} :
    ClosedMixedReach D F G ↔ Vienna08.ClosedMixedReach D F G := by
  constructor
  · intro h
    induction h with
    | base hs hc => exact .base hs hc
    | elementary _ hFG hs hc hEdge ih => exact .elementary ih hFG hs hc hEdge
    | linear _ hFG hs hc hEdge ih => exact .linear ih hFG hs hc ⟨hEdge.generator⟩
    | fixedCurve _ hFG hs hc hEdge ih => exact .fixedCurve ih hFG hs hc ⟨hEdge.generator⟩
  · intro h
    induction h with
    | base hs hc => exact .base hs hc
    | elementary _ hFG hs hc hEdge ih => exact .elementary ih hFG hs hc hEdge
    | linear _ hFG hs hc hEdge ih => exact .linear ih hFG hs hc ⟨hEdge.generator⟩
    | fixedCurve _ hFG hs hc hEdge ih => exact .fixedCurve ih hFG hs hc ⟨hEdge.generator⟩

private theorem p10_weight_eq : weight = Vienna08.weight := rfl
private theorem p10_coeff_eq {n : ℕ} :
    @adjugateCoefficient n = @Vienna08.adjugateCoefficient n := rfl
private theorem p10_force_eq : entropyForce = Vienna08.entropyForce := rfl
private theorem p10_gradient_eq : tiltedGradient = Vienna08.tiltedGradient := rfl
private theorem p10_hessian_eq : hessianMatrix = Vienna08.hessianMatrix := rfl
private theorem p10_entropyHessian_eq : entropyHessianMatrix = Vienna08.entropyHessianMatrix := rfl
private theorem apply3_bridge {α β γ δ : Type*} {f g : α → β → γ → δ}
    (hf : f = g) {x x' : α} {y y' : β} {z z' : γ}
    (hx : x = x') (hy : y = y') (hz : z = z') :
    f x y z = g x' y' z' := by
  cases hf
  cases hx
  cases hy
  cases hz
  rfl

private theorem p10_manuscriptWeight_eq : manuscriptWeight = Vienna08.manuscriptWeight :=
  funext fun ρ => funext fun q =>
    apply3_bridge p10_weight_eq (congrFun (congrFun p10_force_eq ρ) q)
      (congrFun (congrFun (congrFun p10_gradient_eq ρ) 0) q)
      (apply3_bridge (p10_coeff_eq (n := 15))
        (congrFun (congrFun (congrFun p10_hessian_eq ρ) 0) q)
        (congrFun (congrFun p10_entropyHessian_eq ρ) q)
        (congrFun (congrFun p10_force_eq ρ) q))
private theorem p10_pauliBasis_eq : pauliBasis = Vienna08.pauliBasis := rfl
private theorem p10_domain_eq : strictDomain = Vienna08.strictDomain := rfl
private theorem p10_ball_eq : initialTiltBall = Vienna08.initialTiltBall := rfl
private theorem p10_affine_eq : affineState = Vienna08.affineState := rfl
private theorem closest_transport
    {B B' : Fin 15 → Operator} {dom dom' : Set Coord} {w w' : Coord → Coord}
    {z z' : ℝ} (hB : B = B') (hd : dom = dom') (hw : w = w') (hz : z = z') :
    affineState B (fun i => (∫ q in dom, w q i) / z) =
      Vienna08.affineState B' (fun i => (∫ q in dom', w' q i) / z') := by
  cases hB
  cases hd
  cases hw
  cases hz
  exact congrFun (congrFun p10_affine_eq _) _

private theorem p10_closest_eq : manuscriptClosestSeparable = Vienna08.manuscriptClosestSeparable :=
  funext fun ρ =>
    closest_transport p10_pauliBasis_eq
      ((congrFun p10_domain_eq _).trans (congrArg Vienna08.strictDomain p10_pauliBasis_eq))
      (congrFun p10_manuscriptWeight_eq ρ)
      (congrArg (fun s : Set Coord => ((volume : Measure Coord) s).toReal) p10_ball_eq)

private theorem p10_separable_eq : isSeparable = Vienna08.isSeparable := rfl
private theorem p10_crossEntropy_eq : operatorCrossEntropy = Vienna08.operatorCrossEntropy := rfl
private theorem p10_entropy_eq : manuscriptRelativeEntropy = Vienna08.manuscriptRelativeEntropy := by
  funext ρ A
  simp only [manuscriptRelativeEntropy, Vienna08.manuscriptRelativeEntropy, p10_crossEntropy_eq]
private theorem p10_entanglement_eq :
    manuscriptRelativeEntropyOfEntanglement = Vienna08.manuscriptRelativeEntropyOfEntanglement := by
  funext ρ
  simp only [manuscriptRelativeEntropyOfEntanglement, Vienna08.manuscriptRelativeEntropyOfEntanglement,
    p10_entropy_eq, p10_separable_eq]

private theorem fixed_result_transport
    {w w' : Operator → Coord → Coord} {dom dom' : Set Coord}
    {S S' : Operator → Prop} {C C' : Operator → Operator}
    {F F' R R' : Operator → Operator → EReal} {Ent Ent' : Operator → EReal}
    (hw : w = w') (hd : dom = dom') (hs : S = S') (hc : C = C')
    (hf : F = F') (he : Ent = Ent') (hr : R = R') (ρ : Operator)
    (h : (∀ i : Fin 15, IntegrableOn (fun q => w' ρ q i) dom') ∧ S' (C' ρ) ∧
      IsMinOn (F' ρ) {A : Operator | S' A} (C' ρ) ∧ Ent' ρ = R' ρ (C' ρ)) :
    (∀ i : Fin 15, IntegrableOn (fun q => w ρ q i) dom) ∧ S (C ρ) ∧
      IsMinOn (F ρ) {A : Operator | S A} (C ρ) ∧ Ent ρ = R ρ (C ρ) := by
  cases hw
  cases hd
  cases hs
  cases hc
  cases hf
  cases he
  cases hr
  exact h

theorem _root_.Vienna08.Palomar.fixed_integral {ρ : Operator} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (∀ i : Fin 15, IntegrableOn (fun q => manuscriptWeight ρ q i) (strictDomain pauliBasis)) ∧
    isSeparable (manuscriptClosestSeparable ρ) ∧
    IsMinOn (operatorCrossEntropy ρ) {A : Operator | isSeparable A} (manuscriptClosestSeparable ρ) ∧
    manuscriptRelativeEntropyOfEntanglement ρ =
      manuscriptRelativeEntropy ρ (manuscriptClosestSeparable ρ) := by
  exact fixed_result_transport p10_manuscriptWeight_eq
    ((congrFun p10_domain_eq _).trans (congrArg Vienna08.strictDomain p10_pauliBasis_eq))
    p10_separable_eq p10_closest_eq p10_crossEntropy_eq p10_entanglement_eq p10_entropy_eq
    ρ (Vienna08.manuscriptTheoremOne hρ htr)

noncomputable def comparisonEntropy (u : ℝ) : ℝ :=
  (manuscriptRelativeEntropyOfEntanglement (simpleSpectrumFamily u)).toReal

theorem _root_.Vienna08.Palomar.non_Liouvillian_entropy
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
    Vienna08.manuscriptTheoremTwo_with_simpleSpectrum_and_minimum hab hS
  have hEq : comparisonEntropy = Vienna08.Palomar.comparisonEntropy := by rfl
  have ha : AnalyticAt ℝ comparisonEntropy u := hEq ▸ Vienna08.Palomar.comparisonEntropy_analyticAt hu
  refine ⟨u, huI, hu, ha, hpd, htr, hanti, hpos, hpoly, ⟨A, hA, hmin, ?_⟩, ?_⟩
  · exact (congrFun hEq u).trans ((Vienna08.Palomar.comparisonEntropy_eq hu).trans hvalue)
  · intro G hreach
    have heq : (optimizerAmbientMap u (meromorphicGerm comparisonEntropy ha.meromorphicAt)) =
        Vienna08.optimizerAmbientMap u (Vienna08.meromorphicGerm Vienna08.Palomar.comparisonEntropy
          (Vienna08.Palomar.comparisonEntropy_analyticAt hu).meromorphicAt) := by
      apply congrArg (fun z => Vienna08.optimizerAmbientMap u z)
      exact (Vienna08.meromorphicGerm_eq_iff ha.meromorphicAt (Vienna08.Palomar.comparisonEntropy_analyticAt hu).meromorphicAt).2 (Filter.EventuallyEq.of_eq hEq)
    rw [heq, Vienna08.Palomar.comparisonEntropy_meromorphicGerm hu]
    exact hG G (closedMixedReach_iff_original.mp hreach)

end Vienna08Statement

#print axioms Vienna08.Palomar.fixed_integral
#print axioms Vienna08.Palomar.non_Liouvillian_entropy
