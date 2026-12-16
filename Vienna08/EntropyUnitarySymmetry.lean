module

public import Vienna08.TiltedSpectralGraph
public import Vienna08.EntropyMinimizer
public import Vienna08.PauliCompleteness

@[expose] public section

open Matrix Set MeasureTheory
open scoped ComplexOrder Interval

namespace Vienna08
set_option maxHeartbeats 700000

theorem scalarLogDivDiff_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < scalarLogDivDiff a b := by
  rw [← scalar_logDivDiff_integral ha hb]
  have hcont : ContinuousOn (fun u : ℝ => 1 / ((1-u+u*a)*(1-u+u*b))) (Icc 0 1) := by
    apply continuousOn_const.div
    · exact (((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).mul
        ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const))).continuousOn
    · intro u hu
      exact mul_ne_zero (scalarLogSegment_pos ha hu).ne' (scalarLogSegment_pos hb hu).ne'
  have hpos (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
      0 < 1 / ((1-u+u*a)*(1-u+u*b)) :=
    one_div_pos.mpr (mul_pos (scalarLogSegment_pos ha (Ioc_subset_Icc_self hu))
      (scalarLogSegment_pos hb (Ioc_subset_Icc_self hu)))
  exact intervalIntegral.integral_pos zero_lt_one hcont
    (fun u hu => (hpos u hu).le) ⟨1, by norm_num, by norm_num [ha,hb,mul_pos ha hb]⟩

/-- The derivative of the matrix logarithm is invertible as a linear map on
all matrix directions at a positive-definite matrix. -/
theorem dLog_injective {A : Operator} (hA : A.PosDef) :
    Function.Injective (dLog A) := by
  obtain ⟨U,s,hs,h⟩ := exists_positive_eigenbasis hA
  let φ := (Unitary.conjStarAlgAut ℂ Operator U).toAlgEquiv
  intro V W he
  rw [dLog_of_eigenbasis hA U s hs h, dLog_of_eigenbasis hA U s hs h] at he
  change φ (spectralDividedDifference s (φ.symm V)) =
    φ (spectralDividedDifference s (φ.symm W)) at he
  apply φ.symm.injective
  ext i j
  have hc := congrArg (fun M : Operator => M i j) (φ.injective he)
  change (φ.symm V) i j * (scalarLogDivDiff (s i) (s j) : ℂ) =
    (φ.symm W) i j * (scalarLogDivDiff (s i) (s j) : ℂ) at hc
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (scalarLogDivDiff_pos (hs i) (hs j)).ne') hc

theorem trace_unitary_conj (U : unitary Operator) (A : Operator) :
    (Unitary.conjStarAlgAut ℂ Operator U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply]
  change (((U : Operator) * A) * star (U : Operator)).trace = A.trace
  rw [trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

theorem traceLog_unitary_conj_both (U : unitary Operator) (ρ : Operator)
    {A : Operator} (hA : A.PosDef)
    (hUA : (Unitary.conjStarAlgAut ℂ Operator U A).PosDef) :
    traceLog (Unitary.conjStarAlgAut ℂ Operator U ρ)
      (Unitary.conjStarAlgAut ℂ Operator U A) = traceLog ρ A := by
  unfold traceLog
  rw [resolventLog_conj U hA hUA, ← map_mul, trace_unitary_conj]

theorem unique_entropy_minimizer_fixed_of_symmetry {ρ : Operator} (hρ : ρ.PosDef)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q)
    (φ : Coord → Coord) (hmaps : MapsTo φ pptPauliDomain pptPauliDomain)
    (hvalue : extendedEntropyObjective ρ (φ q) = extendedEntropyObjective ρ q) :
    φ q = q := by
  obtain ⟨r,_,hr⟩ := exists_unique_entropy_minimizer hρ
  have hq' := hr q ⟨hq,hmin⟩
  have hφ : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain (φ q) :=
    fun s hs => hvalue.trans_le (hmin hs)
  exact (hr (φ q) ⟨hmaps hq,hφ⟩).trans hq'.symm


theorem posDef_unitary_conj (U : unitary Operator) {A : Operator} (hA : A.PosDef) :
    (Unitary.conjStarAlgAut ℂ Operator U A).PosDef := by
  rw [Unitary.conjStarAlgAut_apply]
  exact (Unitary.isUnit_coe (U := U)).posDef_star_right_conjugate_iff.2 hA

/-- A symmetry of the input and PPT constraint fixes the positive-definite
optimum. The proof uses strict convexity only on finite objective values. -/
theorem entropy_optimum_fixed_unitary {ρ : Operator} (hρ : ρ.PosDef)
    (U : unitary Operator)
    (hρU : Unitary.conjStarAlgAut ℂ Operator U ρ = ρ)
    (hPPT : ∀ {A : Operator}, isPPT A → isPPT (Unitary.conjStarAlgAut ℂ Operator U A))
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q) :
    Unitary.conjStarAlgAut ℂ Operator U (affineState pauliBasis q) =
      affineState pauliBasis q := by
  let φ := (Unitary.conjStarAlgAut ℂ Operator U).toAlgEquiv
  let F := fun z : Coord => pauliCoordinates (φ (affineState pauliBasis z))
  have hrec {z : Coord} (hz : z ∈ pptPauliDomain) :
      affineState pauliBasis (F z) = φ (affineState pauliBasis z) :=
    affinePauli_reconstruct (hPPT hz).1.1.1 (hPPT hz).1.2
  have hmaps : MapsTo F pptPauliDomain pptPauliDomain := by
    intro z hz
    change isPPT (affineState pauliBasis (F z))
    rw [hrec hz]
    exact hPPT hz
  have h0 : (0 : Coord) ∈ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure (strictDomain_zero pauliBasis)
  have hfin : extendedEntropyObjective ρ q ≠ ⊤ := by
    apply LT.lt.ne (lt_of_le_of_lt (hmin h0) ?_)
    rw [extendedEntropyObjective_strict hρ.posSemidef (strictDomain_zero pauliBasis).1]
    exact EReal.coe_lt_top _
  have hA := entropy_finite_implies_positive hρ hq hfin
  have hAu : positiveDefinite (affineState pauliBasis (F q)) := by
    rw [hrec hq]
    exact positiveDefinite_iff_matrix.mpr (posDef_unitary_conj U (positiveDefinite_iff_matrix.mp hA))
  have hvalue : extendedEntropyObjective ρ (F q) = extendedEntropyObjective ρ q := by
    rw [extendedEntropyObjective_strict hρ.posSemidef hAu,
      extendedEntropyObjective_strict hρ.posSemidef hA]
    unfold entropyObjective
    rw [hrec hq]
    have h := traceLog_unitary_conj_both U ρ (positiveDefinite_iff_matrix.mp hA)
      (posDef_unitary_conj U (positiveDefinite_iff_matrix.mp hA))
    rw [hρU] at h
    rw [show traceLog ρ (φ (affineState pauliBasis q)) =
      traceLog ρ (affineState pauliBasis q) from h]
  have hfix := unique_entropy_minimizer_fixed_of_symmetry hρ hq hmin F hmaps hvalue
  change φ (affineState pauliBasis q) = affineState pauliBasis q
  rw [← hrec hq, hfix]

end Vienna08
