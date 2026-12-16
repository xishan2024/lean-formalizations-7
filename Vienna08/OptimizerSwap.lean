module

public import Vienna08.OptimizerTranspose
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

open Matrix Set
open scoped ComplexOrder Interval

namespace Vienna08
set_option maxHeartbeats 900000

noncomputable def tensorSwapMatrix : Operator ≃ₐ[ℝ] Operator :=
  Matrix.reindexAlgEquiv ℝ ℂ (Equiv.prodComm Qubit Qubit)

theorem tensorSwapMatrix_entry (A : Operator) (i j : Basis) :
    tensorSwapMatrix A i j = A (i.2,i.1) (j.2,j.1) := rfl

theorem tensorSwapMatrix_trace (A : Operator) : (tensorSwapMatrix A).trace = A.trace := by
  unfold Matrix.trace
  change (∑ i : Basis, A (Equiv.prodComm Qubit Qubit i) (Equiv.prodComm Qubit Qubit i)) =
    ∑ i : Basis, A i i
  exact Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun i : Basis => A i i)

theorem tensorSwapMatrix_partialTranspose (A : Operator) :
    partialTranspose (tensorSwapMatrix A) = tensorSwapMatrix (partialTranspose A)ᵀ := rfl

theorem tensorSwapMatrix_posSemidef {A : Operator} (hA : A.PosSemidef) :
    (tensorSwapMatrix A).PosSemidef := hA.submatrix (Equiv.prodComm Qubit Qubit)

theorem tensorSwapMatrix_posDef {A : Operator} (hA : A.PosDef) :
    (tensorSwapMatrix A).PosDef := hA.submatrix (Equiv.prodComm Qubit Qubit).injective

theorem tensorSwapMatrix_preserves_PPT {A : Operator} (hA : isPPT A) :
    isPPT (tensorSwapMatrix A) := by
  refine ⟨⟨positiveSemidefinite_iff_matrix.mpr
    (tensorSwapMatrix_posSemidef (positiveSemidefinite_iff_matrix.mp hA.1.1)),
      (tensorSwapMatrix_trace A).trans hA.1.2⟩,?_⟩
  rw [tensorSwapMatrix_partialTranspose]
  exact positiveSemidefinite_iff_matrix.mpr (tensorSwapMatrix_posSemidef
    (Matrix.posSemidef_transpose_iff.mpr (positiveSemidefinite_iff_matrix.mp hA.2)))

theorem tensorSwap_logSegment (A : Operator) (u : ℝ) :
    logSegment (tensorSwapMatrix A) u = tensorSwapMatrix (logSegment A u) := by
  unfold logSegment
  rw [map_add, map_smul, map_smul, map_one]

theorem tensorSwap_resolventLog {A : Operator} (hA : A.PosDef) :
    resolventLog (tensorSwapMatrix A) = tensorSwapMatrix (resolventLog A) := by
  ext i j
  rw [tensorSwapMatrix_entry]
  change (∫ u in (0 : ℝ)..1, ((tensorSwapMatrix A-1)*(logSegment (tensorSwapMatrix A) u)⁻¹) i j) =
    ∫ u in (0 : ℝ)..1, ((A-1)*(logSegment A u)⁻¹) (i.2,i.1) (j.2,j.1)
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have hp := (Matrix.isUnit_iff_isUnit_det _).mp (logSegment_isUnit hA hu)
  have hinv : (tensorSwapMatrix (logSegment A u))⁻¹ = tensorSwapMatrix ((logSegment A u)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, Matrix.mul_nonsing_inv _ hp, map_one]
  change ((tensorSwapMatrix A-1)*(logSegment (tensorSwapMatrix A) u)⁻¹) i j =
    ((A-1)*(logSegment A u)⁻¹) (i.2,i.1) (j.2,j.1)
  rw [tensorSwap_logSegment, hinv, ← map_one tensorSwapMatrix, ← map_sub, ← map_mul, tensorSwapMatrix_entry]
  rw [map_one]

theorem tensorSwap_traceLog (ρ : Operator) {A : Operator} (hA : A.PosDef) :
    traceLog (tensorSwapMatrix ρ) (tensorSwapMatrix A) = traceLog ρ A := by
  unfold traceLog
  rw [tensorSwap_resolventLog hA, ← map_mul, tensorSwapMatrix_trace]

theorem entropy_optimum_fixed_tensorSwap {ρ : Operator} (hρ : ρ.PosDef)
    (hs : tensorSwapMatrix ρ = ρ) {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q) :
    tensorSwapMatrix (affineState pauliBasis q) = affineState pauliBasis q := by
  let F := fun z : Coord => pauliCoordinates (tensorSwapMatrix (affineState pauliBasis z))
  have hrec {z : Coord} (hz : z ∈ pptPauliDomain) :
      affineState pauliBasis (F z) = tensorSwapMatrix (affineState pauliBasis z) :=
    affinePauli_reconstruct (tensorSwapMatrix_preserves_PPT hz).1.1.1
      (tensorSwapMatrix_preserves_PPT hz).1.2
  have hmaps : MapsTo F pptPauliDomain pptPauliDomain := by
    intro z hz
    change isPPT (affineState pauliBasis (F z))
    rw [hrec hz]
    exact tensorSwapMatrix_preserves_PPT hz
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
    exact positiveDefinite_iff_matrix.mpr (tensorSwapMatrix_posDef (positiveDefinite_iff_matrix.mp hA))
  have hvalue : extendedEntropyObjective ρ (F q) = extendedEntropyObjective ρ q := by
    rw [extendedEntropyObjective_strict hρ.posSemidef hAu,
      extendedEntropyObjective_strict hρ.posSemidef hA]
    unfold entropyObjective
    rw [hrec hq]
    have h := tensorSwap_traceLog ρ (positiveDefinite_iff_matrix.mp hA)
    rw [hs] at h
    rw [h]
  rw [← hrec hq, unique_entropy_minimizer_fixed_of_symmetry hρ hq hmin F hmaps hvalue]

theorem rho_zeroDelta_symm_tensorSwap (p v u : ℝ) : tensorSwapMatrix (rho p 0 v u) = rho p 0 v u := by
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  rw [tensorSwapMatrix_entry]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [rho]

theorem rho_zeroDelta_optimum_equal_middle {p v u : ℝ}
    (hρ : (rho p 0 v u).PosDef) {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (rho p 0 v u)) pptPauliDomain q) :
    affineState pauliBasis q (0,1) (0,1) = affineState pauliBasis q (1,0) (1,0) := by
  have h := congrArg (fun A : Operator => A (1,0) (1,0))
    (entropy_optimum_fixed_tensorSwap hρ (rho_zeroDelta_symm_tensorSwap p v u) hq hmin)
  exact h

end Vienna08
