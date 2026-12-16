module

public import Vienna08.PauliChart
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

open Matrix
open scoped Kronecker

namespace Vienna08

def localPauliMatrix (i : Fin 4) : Matrix Qubit Qubit ℂ := pauliQubit i

def localPauliNeg (i j : Fin 4) : Bool :=
  decide (i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j)

theorem localPauliMatrix_selfAdjoint (i : Fin 4) :
    (localPauliMatrix i)ᴴ = localPauliMatrix i := by
  ext j k
  change star (pauliQubit i k j) = pauliQubit i j k
  exact (pauliQubit_hermitian i k j).symm

theorem localPauliMatrix_square (i : Fin 4) :
    localPauliMatrix i * localPauliMatrix i = 1 := by
  ext j k
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [localPauliMatrix, pauliQubit, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Complex.I_mul_I]

theorem localPauliMatrix_conjugate (i j : Fin 4) :
    localPauliMatrix i * localPauliMatrix j * localPauliMatrix i =
      if localPauliNeg i j then -(localPauliMatrix j) else localPauliMatrix j := by
  split
  · rename_i h
    ext r s
    simp only [Matrix.mul_apply, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
      norm_num [localPauliNeg] at h <;>
      norm_num [localPauliMatrix, pauliQubit, Fin.sum_univ_two, Complex.I_mul_I]
  · rename_i h
    ext r s
    simp only [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
      norm_num [localPauliNeg] at h <;>
      norm_num [localPauliMatrix, pauliQubit, Fin.sum_univ_two, Complex.I_mul_I]

theorem localPauliMatrix_transpose (i : Fin 4) :
    (localPauliMatrix i)ᵀ = if i.val = 2 then -(localPauliMatrix i) else localPauliMatrix i := by
  split
  · rename_i h
    ext r s
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      norm_num at h <;> norm_num [localPauliMatrix, pauliQubit]
  · rename_i h
    ext r s
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      norm_num at h <;> norm_num [localPauliMatrix, pauliQubit]

theorem pauliProduct_kronecker (i j : Fin 4) :
    pauliProduct i j = localPauliMatrix i ⊗ₖ localPauliMatrix j := rfl


def pauliPairNeg (a b i j : Fin 4) : Bool :=
  localPauliNeg a i != localPauliNeg b j

theorem pauliProduct_square (a b : Fin 4) :
    pauliProduct a b * pauliProduct a b = 1 := by
  rw [pauliProduct_kronecker, ← Matrix.mul_kronecker_mul,
    localPauliMatrix_square, localPauliMatrix_square, Matrix.one_kronecker_one]

theorem pauliProduct_conjugate (a b i j : Fin 4) :
    pauliProduct a b * pauliProduct i j * pauliProduct a b =
      if pauliPairNeg a b i j then -(pauliProduct i j) else pauliProduct i j := by
  simp only [pauliProduct_kronecker, ← Matrix.mul_kronecker_mul, localPauliMatrix_conjugate]
  cases ha : localPauliNeg a i <;> cases hb : localPauliNeg b j <;>
    ext r s <;> simp [ha, hb, pauliPairNeg, Matrix.kronecker, Matrix.kroneckerMap_apply]

theorem pauliProduct_partialTranspose (i j : Fin 4) :
    partialTranspose (pauliProduct i j) =
      if j.val = 2 then -(pauliProduct i j) else pauliProduct i j := by
  have he : partialTranspose (pauliProduct i j) =
      localPauliMatrix i ⊗ₖ (localPauliMatrix j)ᵀ := rfl
  rw [he, localPauliMatrix_transpose]
  split <;> ext r s <;>
    simp [pauliProduct_kronecker, Matrix.kronecker, Matrix.kroneckerMap_apply]

def conjugationCoordinateNeg (a b : Fin 4) (k : Fin 15) : Bool :=
  pauliPairNeg a b (pauliFirst k) (pauliSecond k)

theorem conjugationCoordinateNeg_covers (k : Fin 15) :
    conjugationCoordinateNeg 1 0 k ∨ conjugationCoordinateNeg 3 0 k ∨
    conjugationCoordinateNeg 0 1 k ∨ conjugationCoordinateNeg 0 3 k := by
  fin_cases k <;> decide

end Vienna08
