module
public import Vienna08.PolynomialLinearFlowDerivation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
open Matrix
open scoped BigOperators
namespace Vienna08
variable {K I : Type*} [NontriviallyNormedField K] [Fintype I] [DecidableEq I]

noncomputable def matrixPolynomialLeftTranslate (M : Matrix I I K) :
    MvPolynomial (I × I) K →+* MvPolynomial (I × I) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun k => ∑ i, MvPolynomial.C (M k.1 i) * MvPolynomial.X (i,k.2))

theorem matrixPolynomialLeftTranslate_eval (M N : Matrix I I K) (p : MvPolynomial (I × I) K) :
    MvPolynomial.eval (fun k => N k.1 k.2) (matrixPolynomialLeftTranslate M p) =
      MvPolynomial.eval (fun k => (M*N) k.1 k.2) p := by
  have hh : (MvPolynomial.eval (fun k : I × I => N k.1 k.2)).comp
      (matrixPolynomialLeftTranslate M) = MvPolynomial.eval (fun k => (M*N) k.1 k.2) := by
    ext a k <;> simp [matrixPolynomialLeftTranslate,Matrix.mul_apply]
  exact RingHom.congr_fun hh p

def matrixRightFlowCoefficients (A : Matrix I I K) (k n : I × I) : K :=
  if n.1 = k.1 then A n.2 k.2 else 0

theorem matrixRightFlowCoefficients_eval_mul (A M : Matrix I I K) (k : I × I) :
    (∑ n : I × I, matrixRightFlowCoefficients A k n * M n.1 n.2) =
      (M*A) k.1 k.2 := by
  classical
  rw [Fintype.sum_prod_type,Matrix.mul_apply]
  simp only [matrixRightFlowCoefficients,ite_mul,zero_mul]
  simp [mul_comm]

def matrixPolynomialVanishing (G : Set (Matrix I I K)) : Set (MvPolynomial (I × I) K) :=
  {p | ∀ M ∈ G, MvPolynomial.eval (fun k => M k.1 k.2) p = 0}

set_option backward.isDefEq.respectTransparency false in
/-- For a multiplicatively closed set, the right-invariant polynomial
vector field associated to a tangent vector stabilizes all its equations. -/
theorem matrixPolynomial_tangent_stabilizes
    (G : Set (Matrix I I K)) (hG : ∀ M ∈ G, ∀ N ∈ G, M*N ∈ G) (A : Matrix I I K)
    (htan : ∀ p ∈ matrixPolynomialVanishing G,
      HasDerivAt (fun t : K => MvPolynomial.eval (fun k : I×I =>
        ((1 : Matrix I I K) + t • A) k.1 k.2) p) 0 0)
    {p : MvPolynomial (I × I) K} (hp : p ∈ matrixPolynomialVanishing G) :
    polynomialLinearFlowDerivation (matrixRightFlowCoefficients A) p ∈ matrixPolynomialVanishing G := by
  intro M hM
  have htrans : matrixPolynomialLeftTranslate M p ∈ matrixPolynomialVanishing G := by
    intro N hN
    rw [matrixPolynomialLeftTranslate_eval]
    exact hp _ (hG M hM N hN)
  have ht := htan _ htrans
  simp_rw [matrixPolynomialLeftTranslate_eval,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at ht
  let z (s : K) (k : I×I) := (M+s • (M*A)) k.1 k.2
  have hz (i : I×I) : HasDerivAt (fun s => z s i)
      (∑ j, matrixRightFlowCoefficients A i j * z 0 j) 0 := by
    have hh (j : I×I) : z 0 j = M j.1 j.2 := by simp [z]
    simp_rw [hh]
    rw [matrixRightFlowCoefficients_eval_mul]
    change HasDerivAt (fun s => M i.1 i.2 + s * (M*A) i.1 i.2) ((M*A) i.1 i.2) 0
    simpa only [id,one_mul] using ((hasDerivAt_id (0:K)).mul_const ((M*A) i.1 i.2)).const_add (M i.1 i.2)
  have hv := hasDerivAt_eval_polynomial_linearFlow
    (matrixRightFlowCoefficients A) z 0 hz p
  have h := hv.unique ht
  simpa [z] using h

#print axioms matrixPolynomial_tangent_stabilizes
end Vienna08
