module
public import Vienna08.PolynomialLinearFlowDerivation

@[expose] public section
open scoped BigOperators Topology
namespace Vienna08
variable {K I : Type*} [NontriviallyNormedField K] [Fintype I]

set_option backward.isDefEq.respectTransparency false in
/-- Analyticity is preserved by evaluation of any multivariate polynomial. -/
theorem analyticAt_eval_polynomial [CompleteSpace K]
    (z : K → I → K) (t : K) (hz : ∀ i, AnalyticAt K (fun s => z s i) t)
    (p : MvPolynomial I K) : AnalyticAt K (fun s => MvPolynomial.eval (z s) p) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const (v:=a) (x:=t))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (hz i)

/-- Any analytic constant linear flow remains locally in a system of
polynomial equations stable under its actual polynomial vector field. -/
theorem polynomial_linearFlow_preserves_stable_equations [CharZero K] [CompleteSpace K]
    (A : I → I → K) (S : Set (MvPolynomial I K)) (z : K → I → K) (t : K)
    (ha : ∀ i, AnalyticAt K (fun s => z s i) t)
    (hD : ∀ s i, HasDerivAt (fun q => z q i) (∑ j, A i j * z s j) s)
    (hS : ∀ p ∈ S, polynomialLinearFlowDerivation A p ∈ S)
    (hzero : ∀ p ∈ S, MvPolynomial.eval (z t) p = 0)
    {p : MvPolynomial I K} (hp : p ∈ S) :
    ∀ᶠ s in 𝓝 t, MvPolynomial.eval (z s) p = 0 := by
  apply analytic_flow_of_stable_equations S (polynomialLinearFlowDerivation A)
    (fun p s => MvPolynomial.eval (z s) p) t (fun q _ => analyticAt_eval_polynomial z t ha q)
    hS (fun q _ => Filter.Eventually.of_forall fun s =>
      (hasDerivAt_eval_polynomial_linearFlow A z s (hD s) q).deriv) hzero hp

#print axioms polynomial_linearFlow_preserves_stable_equations
end Vienna08
