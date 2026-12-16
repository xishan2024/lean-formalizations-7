module
public import Vienna08.MatrixPolynomialTangentStability
public import Vienna08.MatrixExponentialOrbitSplit

@[expose] public section
open Matrix NormedSpace Filter
open scoped BigOperators Topology
namespace Vienna08
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def matrixPolynomialRightTranslate (M : Matrix I I ℂ) :
    MvPolynomial (I × I) ℂ →+* MvPolynomial (I × I) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun k => ∑ i, MvPolynomial.X (k.1,i) * MvPolynomial.C (M i k.2))

theorem matrixPolynomialRightTranslate_eval (M N : Matrix I I ℂ) (p : MvPolynomial (I × I) ℂ) :
    MvPolynomial.eval (fun k => N k.1 k.2) (matrixPolynomialRightTranslate M p) =
      MvPolynomial.eval (fun k => (N*M) k.1 k.2) p := by
  have hh : (MvPolynomial.eval (fun k : I × I => N k.1 k.2)).comp
      (matrixPolynomialRightTranslate M) = MvPolynomial.eval (fun k => (N*M) k.1 k.2) := by
    ext a <;> simp [matrixPolynomialRightTranslate,Matrix.mul_apply]
  exact RingHom.congr_fun hh p

noncomputable def matrixPolynomialConjugate (P Q : Matrix I I ℂ) (p : MvPolynomial (I × I) ℂ) :
    MvPolynomial (I × I) ℂ :=
  matrixPolynomialRightTranslate Q (matrixPolynomialLeftTranslate P p)

theorem matrixPolynomialConjugate_eval (P Q M : Matrix I I ℂ) (p : MvPolynomial (I × I) ℂ) :
    MvPolynomial.eval (fun k => M k.1 k.2) (matrixPolynomialConjugate P Q p) =
      MvPolynomial.eval (fun k => (P*M*Q) k.1 k.2) p := by
  rw [matrixPolynomialConjugate,matrixPolynomialRightTranslate_eval,
    matrixPolynomialLeftTranslate_eval,Matrix.mul_assoc]

/-- Actual exponential conjugation with an inverse specified as a separate
matrix, useful after entrywise Jordan-coordinate changes. -/
theorem matrix_exp_conj_of_inverse (P Q A : Matrix I I ℂ)
    (hPQ : P*Q=1) (hQP : Q*P=1) (t : ℂ) :
    exp (t • (P*A*Q)) = P*exp (t • A)*Q := by
  let U : (Matrix I I ℂ)ˣ := ⟨P,Q,hPQ,hQP⟩
  have hP : IsUnit P := ⟨U,rfl⟩
  have hq : P⁻¹=Q := Matrix.inv_eq_right_inv hPQ
  have ht : t • (P*A*Q) = P*(t • A)*Q := by rw [Matrix.mul_smul,Matrix.smul_mul]
  rw [ht,← hq]
  exact Matrix.exp_conj P (t • A) hP

#print axioms matrixPolynomialConjugate_eval
#print axioms matrix_exp_conj_of_inverse
end Vienna08
