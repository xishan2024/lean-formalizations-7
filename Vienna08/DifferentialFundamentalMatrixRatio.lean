module
public import Mathlib.RingTheory.Derivation.DifferentialRing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
open Matrix
open scoped Matrix BigOperators
namespace Vienna08

variable {B ι : Type*} [CommRing B] [Fintype ι] [DecidableEq ι]

/-- Pointwise absolute differentiation of a matrix. -/
def differentialMatrix (D : Derivation ℤ B B) (M : Matrix ι ι B) :
    Matrix ι ι B := fun i j => D (M i j)

/-- Matrix product rule from the scalar derivation, with no regularity or
reducedness hypothesis on the coefficient algebra. -/
theorem differentialMatrix_mul (D : Derivation ℤ B B) (Y Z : Matrix ι ι B) :
    differentialMatrix D (Y*Z) = differentialMatrix D Y * Z + Y * differentialMatrix D Z := by
  ext i j
  simp only [differentialMatrix,Matrix.mul_apply,Matrix.add_apply,map_sum,Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The ratio of two invertible fundamental solution matrices for the same
linear system is entrywise constant. The proof also works over a tensor
product differential algebra, not just over a field. -/
theorem differential_fundamentalMatrix_ratio_constant
    (D : Derivation ℤ B B) {A Y Z G : Matrix ι ι B}
    (hY : differentialMatrix D Y = A*Y) (hZ : differentialMatrix D Z = A*Z)
    (hunit : IsUnit Y) (hYG : Y*G = Z) :
    differentialMatrix D G = 0 := by
  have h := congrArg (differentialMatrix D) hYG
  rw [differentialMatrix_mul,hY,hZ,← hYG,Matrix.mul_assoc] at h
  have h0 : Y * differentialMatrix D G = 0 := by
    exact add_left_cancel (h.trans (add_zero (A*(Y*G))).symm)
  obtain ⟨y,hy⟩ := hunit
  have h' := congrArg (fun k : Matrix ι ι B => (↑y⁻¹ : Matrix ι ι B) * k) h0
  rw [← hy,← Matrix.mul_assoc,Units.inv_mul,one_mul,mul_zero] at h'
  exact h'

#print axioms differential_fundamentalMatrix_ratio_constant
end Vienna08
