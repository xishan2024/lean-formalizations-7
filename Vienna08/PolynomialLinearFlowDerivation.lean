module
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Vienna08.AnalyticPolynomialOrbitCriterion

@[expose] public section
open scoped BigOperators Topology
open Filter
namespace Vienna08
variable {K I : Type*} [NontriviallyNormedField K] [Fintype I]

/-- Polynomial vector field associated to a constant linear system. -/
noncomputable def polynomialLinearFlowDerivation (A : I → I → K) :
    Derivation K (MvPolynomial I K) (MvPolynomial I K) :=
  MvPolynomial.mkDerivation K (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)

set_option backward.isDefEq.respectTransparency false in
/-- Actual scalar derivative of every multivariate polynomial along a
solution of the constant linear system. -/
theorem hasDerivAt_eval_polynomial_linearFlow (A : I → I → K)
    (z : K → I → K) (t : K)
    (hz : ∀ i, HasDerivAt (fun s => z s i) (∑ j, A i j * z t j) t)
    (p : MvPolynomial I K) :
    HasDerivAt (fun s => MvPolynomial.eval (z s) p)
      (MvPolynomial.eval (z t) (polynomialLinearFlowDerivation A p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [polynomialLinearFlowDerivation] using (hasDerivAt_const t a)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hi := hz i
    have hE : MvPolynomial.eval (z t) (polynomialLinearFlowDerivation A (MvPolynomial.X i)) =
        ∑ j, A i j * z t j := by
      simp [polynomialLinearFlowDerivation]
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hE,MvPolynomial.eval_X]
    convert hp.mul hi using 1 <;> ring

#print axioms hasDerivAt_eval_polynomial_linearFlow
end Vienna08
