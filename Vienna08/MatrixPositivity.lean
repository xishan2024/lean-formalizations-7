module

public import Vienna08.Foundations
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ComplexOrder Matrix BigOperators

namespace Vienna08

theorem hermitian_iff_matrix {A : Operator} :
    hermitian A ↔ A.IsHermitian := by
  constructor
  · intro h
    ext i j
    change star (A j i) = A i j
    rw [h i j, star_star]
  · intro h i j
    have e := congrArg (fun M : Operator => M j i) h.eq
    exact e.symm

theorem expectation_eq_matrix (A : Operator) (v : Basis → ℂ) :
    expectation A v = (star v ⬝ᵥ (A *ᵥ v)).re := by
  unfold expectation Matrix.mulVec dotProduct
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply, Finset.mul_sum, mul_assoc]

theorem matrixQuadratic_im_eq_zero {A : Operator} (hA : A.IsHermitian)
    (v : Basis → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have h := congrArg Complex.im (hA.star_dotProduct_mulVec_comm v v)
  change (star (star v ⬝ᵥ (A *ᵥ v))).im = _ at h
  rw [Complex.star_def, Complex.conj_im] at h
  linarith

theorem positiveSemidefinite_iff_matrix {A : Operator} :
    positiveSemidefinite A ↔ A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hA, h⟩
    have hA' := hermitian_iff_matrix.mp hA
    exact ⟨hA', fun v => Complex.nonneg_iff.mpr
      ⟨expectation_eq_matrix A v ▸ h v, (matrixQuadratic_im_eq_zero hA' v).symm⟩⟩
  · rintro ⟨hA, h⟩
    exact ⟨hermitian_iff_matrix.mpr hA, fun v =>
      (expectation_eq_matrix A v).symm ▸ (Complex.nonneg_iff.mp (h v)).1⟩

theorem positiveDefinite_iff_matrix {A : Operator} :
    positiveDefinite A ↔ A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hA, h⟩
    have hA' := hermitian_iff_matrix.mp hA
    refine ⟨hA', fun {v} hv => Complex.pos_iff.mpr ?_⟩
    exact ⟨expectation_eq_matrix A v ▸ h v hv, (matrixQuadratic_im_eq_zero hA' v).symm⟩
  · rintro ⟨hA, h⟩
    exact ⟨hermitian_iff_matrix.mpr hA, fun v hv =>
      (expectation_eq_matrix A v).symm ▸ (Complex.pos_iff.mp (h hv)).1⟩

end Vienna08
