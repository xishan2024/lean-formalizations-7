module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section
open Matrix
open scoped PowerSeries BigOperators
namespace Vienna08
variable {I E : Type*} [Fintype I] [CommRing E]

def formalMatrixConst (M : Matrix I I E⟦X⟧) : Matrix I I E :=
  M.map PowerSeries.constantCoeff

noncomputable def formalMatrixFirst (M : Matrix I I E⟦X⟧) : Matrix I I E :=
  M.map (PowerSeries.coeff 1)

theorem formalMatrixConst_mul (M N : Matrix I I E⟦X⟧) :
    formalMatrixConst (M*N) = formalMatrixConst M * formalMatrixConst N :=
  Matrix.map_mul

theorem formalMatrixFirst_mul (M N : Matrix I I E⟦X⟧) :
    formalMatrixFirst (M*N) =
      formalMatrixFirst M * formalMatrixConst N + formalMatrixConst M * formalMatrixFirst N := by
  ext i j
  simp only [formalMatrixFirst,formalMatrixConst,Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,
    map_sum,PowerSeries.coeff_one_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

@[simp] theorem formalMatrixConst_C (M : Matrix I I E) :
    formalMatrixConst (M.map PowerSeries.C) = M := by
  ext i j
  simp [formalMatrixConst,Matrix.map_apply]

@[simp] theorem formalMatrixFirst_C (M : Matrix I I E) :
    formalMatrixFirst (M.map PowerSeries.C) = 0 := by
  ext i j
  simp [formalMatrixFirst,Matrix.map_apply,PowerSeries.coeff_C]

theorem formalMatrix_const_conjugate (P Q : Matrix I I E) (M : Matrix I I E⟦X⟧) :
    formalMatrixConst (P.map PowerSeries.C*M*Q.map PowerSeries.C) =
      P*formalMatrixConst M*Q := by
  simp only [formalMatrixConst_mul,formalMatrixConst_C]

theorem formalMatrix_first_conjugate (P Q : Matrix I I E) (M : Matrix I I E⟦X⟧) :
    formalMatrixFirst (P.map PowerSeries.C*M*Q.map PowerSeries.C) =
      P*formalMatrixFirst M*Q := by
  simp only [formalMatrixFirst_mul,formalMatrixConst_mul,formalMatrixConst_C,formalMatrixFirst_C,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]

#print axioms formalMatrix_first_conjugate
end Vienna08
