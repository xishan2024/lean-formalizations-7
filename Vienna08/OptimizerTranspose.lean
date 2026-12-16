module

public import Vienna08.OptimizerPhase
public import Vienna08.EntropyInteriorBoundary

@[expose] public section

open Matrix Set
open scoped ComplexOrder Interval

namespace Vienna08
set_option maxHeartbeats 700000

theorem logSegment_transpose (A : Operator) (u : ℝ) :
    logSegment Aᵀ u = (logSegment A u)ᵀ := by
  simp [logSegment, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]

theorem logSegment_inv_commutes_sub_one {A : Operator} (hA : A.PosDef)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Commute (A - 1) (logSegment A u)⁻¹ := by
  have h : Commute (A-1) (logSegment A u) := by
    change (A-1)*logSegment A u = logSegment A u*(A-1)
    simp only [logSegment, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
    abel
  obtain ⟨R,hR⟩ := logSegment_isUnit hA hu
  rw [← hR, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  have hc : Commute (A-1) (R : Operator) := hR.symm ▸ h
  exact hc.units_inv_right

theorem resolventLog_transpose {A : Operator} (hA : A.PosDef) :
    resolventLog Aᵀ = (resolventLog A)ᵀ := by
  ext i j
  change (∫ u in (0 : ℝ)..1, ((Aᵀ-1)*(logSegment Aᵀ u)⁻¹) i j) =
    ∫ u in (0 : ℝ)..1, ((A-1)*(logSegment A u)⁻¹) j i
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have h : (Aᵀ-1)*(logSegment Aᵀ u)⁻¹ = ((A-1)*(logSegment A u)⁻¹)ᵀ := by
    rw [logSegment_transpose, ← Matrix.transpose_nonsing_inv]
    have hT : Aᵀ - 1 = (A-1)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [hT, ← Matrix.transpose_mul]
    exact congrArg Matrix.transpose (logSegment_inv_commutes_sub_one hA hu).eq.symm
  exact congrArg (fun M : Operator => M i j) h

theorem traceLog_transpose_both (ρ : Operator) {A : Operator} (hA : A.PosDef) :
    traceLog ρᵀ Aᵀ = traceLog ρ A := by
  unfold traceLog
  rw [resolventLog_transpose hA, Matrix.trace_transpose_mul, Matrix.trace_mul_comm]

theorem transpose_preserves_PPT {A : Operator} (hA : isPPT A) : isPPT Aᵀ := by
  refine ⟨⟨positiveSemidefinite_iff_matrix.mpr
    (Matrix.posSemidef_transpose_iff.mpr (positiveSemidefinite_iff_matrix.mp hA.1.1)),
    hA.1.2⟩,?_⟩
  change positiveSemidefinite (partialTranspose A)ᵀ
  exact positiveSemidefinite_iff_matrix.mpr
    (Matrix.posSemidef_transpose_iff.mpr (positiveSemidefinite_iff_matrix.mp hA.2))

theorem entropy_optimum_fixed_transpose {ρ : Operator} (hρ : ρ.PosDef) (hs : ρᵀ = ρ)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q) :
    (affineState pauliBasis q)ᵀ = affineState pauliBasis q := by
  let F := fun z : Coord => pauliCoordinates (affineState pauliBasis z)ᵀ
  have hrec {z : Coord} (hz : z ∈ pptPauliDomain) :
      affineState pauliBasis (F z) = (affineState pauliBasis z)ᵀ :=
    affinePauli_reconstruct (transpose_preserves_PPT hz).1.1.1 (transpose_preserves_PPT hz).1.2
  have hmaps : MapsTo F pptPauliDomain pptPauliDomain := by
    intro z hz
    change isPPT (affineState pauliBasis (F z))
    rw [hrec hz]
    exact transpose_preserves_PPT hz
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
    exact positiveDefinite_iff_matrix.mpr (positiveDefinite_iff_matrix.mp hA).transpose
  have hvalue : extendedEntropyObjective ρ (F q) = extendedEntropyObjective ρ q := by
    rw [extendedEntropyObjective_strict hρ.posSemidef hAu,
      extendedEntropyObjective_strict hρ.posSemidef hA]
    unfold entropyObjective
    rw [hrec hq]
    rw [← hs, traceLog_transpose_both ρ (positiveDefinite_iff_matrix.mp hA),hs]
  rw [← hrec hq, unique_entropy_minimizer_fixed_of_symmetry hρ hq hmin F hmaps hvalue]

theorem rho_symmetric (p δ v u : ℝ) : (rho p δ v u)ᵀ = rho p δ v u := by
  ext i j
  change rho p δ v u j i = rho p δ v u i j
  by_cases he : i = j
  · subst j
    rfl
  · simp [rho,he,Ne.symm he, and_comm, or_comm]

theorem rho_optimum_entry_is_real {p δ v u : ℝ} (hρ : (rho p δ v u).PosDef)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (rho p δ v u)) pptPauliDomain q)
    (i j : Basis) :
    (affineState pauliBasis q i j).im = 0 := by
  have hs := entropy_optimum_fixed_transpose hρ (rho_symmetric p δ v u) hq hmin
  have hh := hq.1.1.1 i j
  have h := congrArg (fun A : Operator => (A i j).im) hs
  change (affineState pauliBasis q j i).im = (affineState pauliBasis q i j).im at h
  rw [hh] at h
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

end Vienna08
