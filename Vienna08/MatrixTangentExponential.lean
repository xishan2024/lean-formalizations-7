module
public import Vienna08.MatrixPolynomialTangentStability
public import Vienna08.PolynomialLinearFlowStableEquations
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
open Matrix Filter NormedSpace
open scoped BigOperators Topology Matrix.Norms.Operator
namespace Vienna08
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def matrixOrbitEntry (i j : I) : Matrix I I ℂ →L[ℂ] ℂ :=
  (show Matrix I I ℂ →ₗ[ℂ] ℂ from
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

@[simp] theorem matrixOrbitEntry_apply (i j : I) (A : Matrix I I ℂ) :
    matrixOrbitEntry i j A = A i j := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The exponential of a matrix tangent stays in every polynomial equation
of a multiplicatively closed zero locus, near the identity. -/
theorem matrixTangent_exponential_local_polynomial
    (G : Set (Matrix I I ℂ)) (h1 : 1 ∈ G)
    (hG : ∀ M ∈ G, ∀ N ∈ G, M*N ∈ G) (A : Matrix I I ℂ)
    (htan : ∀ p ∈ matrixPolynomialVanishing G,
      HasDerivAt (fun t : ℂ => MvPolynomial.eval (fun k : I×I =>
        ((1 : Matrix I I ℂ) + t • A) k.1 k.2) p) 0 0)
    {p : MvPolynomial (I × I) ℂ} (hp : p ∈ matrixPolynomialVanishing G) :
    ∀ᶠ t in 𝓝 (0:ℂ), MvPolynomial.eval (fun k : I×I => exp (t • A) k.1 k.2) p = 0 := by
  let z (t : ℂ) (k : I×I) := exp (t • A) k.1 k.2
  have hA : AnalyticAt ℂ (fun t : ℂ => t • A) (0:ℂ) := analyticAt_id.smul analyticAt_const
  have he : AnalyticAt ℂ (fun t : ℂ => exp (t • A)) (0:ℂ) := by
    have hm : (0:ℂ) • A ∈ Metric.eball (0 : Matrix I I ℂ)
        (expSeries ℂ (Matrix I I ℂ)).radius := by
      have hrad : (expSeries ℂ (Matrix I I ℂ)).radius = ⊤ := expSeries_radius_eq_top ℂ (Matrix I I ℂ)
      rw [hrad]
      exact edist_lt_top _ _
    have he0 : AnalyticAt ℂ (fun M : Matrix I I ℂ => exp M) ((0:ℂ) • A) :=
      analyticAt_exp_of_mem_ball (𝕂:=ℂ) _ hm
    exact he0.comp (f:=fun t : ℂ => t • A) (x:=0) hA
  have ha (i : I×I) : AnalyticAt ℂ (fun t => z t i) (0:ℂ) :=
    ((matrixOrbitEntry i.1 i.2).analyticAt _).comp he
  have hd (t : ℂ) (i : I×I) :
      HasDerivAt (fun t => z t i) (∑ j, matrixRightFlowCoefficients A i j * z t j) t := by
    rw [show (∑ j, matrixRightFlowCoefficients A i j * z t j) = (exp (t • A)*A) i.1 i.2 from
      matrixRightFlowCoefficients_eval_mul A (exp (t • A)) i]
    exact (matrixOrbitEntry i.1 i.2).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)
  have hzero (q) (hq : q ∈ matrixPolynomialVanishing G) :
      MvPolynomial.eval (z 0) q = 0 := by
    simpa only [z,zero_smul,exp_zero] using hq 1 h1
  exact polynomial_linearFlow_preserves_stable_equations (matrixRightFlowCoefficients A)
    (matrixPolynomialVanishing G) z 0 ha hd (fun _ => matrixPolynomial_tangent_stabilizes G hG A htan)
    hzero hp

#print axioms matrixTangent_exponential_local_polynomial
end Vienna08
