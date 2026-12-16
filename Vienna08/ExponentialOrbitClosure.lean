module
public import Vienna08.HolomorphicPolynomialGerms
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

open Filter Polynomial
open scoped Topology RatFunc BigOperators

namespace Vienna08
set_option maxHeartbeats 2200000

theorem exponential_polynomial_fiber_substitution {ι : Type*}
    (u : ℝ) (s : Finset ι) (w : ι → ℂ) (p : ι → ℂ[X])
    (h : ∀ᶠ t in 𝓝[≠] (u:ℂ), ∑ i ∈ s, (p i).eval t * Complex.exp (w i*t)=0)
    (g : ι → ℂ)
    (hg : ∀ i∈s, ∀ j∈s, w i=w j → g i=g j) (t : ℂ) :
    ∑ i ∈ s, (p i).eval t*g i=0 := by
  let T := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u) (realParameterGerm u)
  let e := evalTranscendentalRatFunc T (algebraicGerm_parameter_transcendental u)
  let P := algebraMap ℂ[X] (RatFunc ℂ)
  let φ (i : ι) : ℂ → ℂ := fun z => (p i).eval z * Complex.exp (w i*z)
  have hφ (i : ι) : AnalyticAt ℂ (φ i) (u:ℂ) :=
    (complexPolynomial_eval_analytic u (p i)).mul (holomorphicExp_analyticAt u (w i))
  have hA := Finset.analyticAt_sum s (fun i _ => hφ i)
  have h0 : holomorphicGermEmbedding (∑ i∈s,φ i) hA=0 := by
    have he : (∑ i∈s,φ i) =ᶠ[𝓝[≠] (u:ℂ)] fun _ => (0:ℂ) := by
      filter_upwards [h] with z hz
      simpa only [Finset.sum_apply,φ] using hz
    rw [(holomorphicGermEmbedding_eq_iff hA analyticAt_const).mpr he,
      holomorphicGermEmbedding_const,map_zero]
  have heq (i : ι) :
      holomorphicGermEmbedding (φ i) (hφ i)=e (P (p i))*holomorphicExpGerm u (w i) := by
    change holomorphicGermEmbedding ((fun z => (p i).eval z)*(fun z => Complex.exp (w i*z))) _ = _
    rw [holomorphicGermEmbedding_mul (complexPolynomial_eval_analytic u (p i)) (holomorphicExp_analyticAt u (w i)),holomorphicGermEmbedding_polynomial]
    rfl
  have hp : (∑ i∈s,e (P (p i))*holomorphicExpGerm u (w i))=0 := by
    rw [holomorphicGermEmbedding_finset_sum u s φ hφ] at h0
    simpa only [heq] using h0
  let q (i : ι) := algebraMap ℂ (RatFunc ℂ) (g i)
  have hq : ∑ i∈s,P (p i)*q i=0 :=
    exponential_weight_substitution_of_fibers u s w (fun i => P (p i)) hp q
      (fun a ha b hb he => congrArg (algebraMap ℂ (RatFunc ℂ)) (hg a ha b hb he))
  have hP : (∑ i∈s,p i*C (g i))=0 := by
    apply RatFunc.algebraMap_injective ℂ
    simpa only [P,q,map_sum,map_mul,map_zero,RatFunc.algebraMap_C,RatFunc.algebraMap_eq_C] using hq
  have hh := congrArg (evalRingHom t) hP
  simpa only [map_sum,map_mul,map_zero,coe_evalRingHom,eval_C] using hh

noncomputable def exponentialOrbitWeight {ι : Type*} (a : ι → ℂ) (m : ι →₀ ℕ) : ℂ :=
  m.sum (fun i k => (k:ℂ)*a i)

noncomputable def orbitCharacter {ι : Type*} (z : ι → ℂ) (m : ι →₀ ℕ) : ℂ :=
  m.prod (fun i k => z i^k)

theorem orbitCharacter_exponential {ι : Type*} (a : ι → ℂ) (m : ι →₀ ℕ) (t : ℂ) :
    orbitCharacter (fun i => Complex.exp (a i*t)) m = Complex.exp (exponentialOrbitWeight a m*t) := by
  unfold orbitCharacter exponentialOrbitWeight Finsupp.sum Finsupp.prod
  rw [Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [mul_assoc,Complex.exp_nat_mul]

theorem polynomial_curve_orbit_evaluation {ι : Type*} (Q : MvPolynomial ι ℂ[X])
    (z : ι → ℂ) (t : ℂ) :
    Q.eval₂ (evalRingHom t) z =
        ∑ m ∈ Q.support, (Q.coeff m).eval t * orbitCharacter z m := by
  classical
  change MvPolynomial.eval₂Hom (evalRingHom t) z Q = _
  calc
    _ = MvPolynomial.eval₂Hom (evalRingHom t) z (∑ m∈Q.support,MvPolynomial.monomial m (Q.coeff m)) :=
      congrArg (MvPolynomial.eval₂Hom (evalRingHom t) z) Q.as_sum
    _ = _ := by simp only [map_sum,MvPolynomial.eval₂Hom_monomial,coe_evalRingHom,orbitCharacter]

/-- Every polynomial equation holding on the analytic exponential orbit
also holds after independent substitution in its weight torus and in the
polynomial coordinate. This is the polynomial-separation portion of the
Jordan one-parameter subgroup argument. -/
theorem polynomial_exponential_orbit_closure {ι : Type*} (u : ℝ)
    (Q : MvPolynomial ι ℂ[X]) (a z : ι → ℂ)
    (h : ∀ᶠ t in 𝓝[≠] (u:ℂ), Q.eval₂ (evalRingHom t) (fun i => Complex.exp (a i*t))=0)
    (hz : ∀ m n : ι →₀ ℕ, exponentialOrbitWeight a m=exponentialOrbitWeight a n →
      orbitCharacter z m=orbitCharacter z n)
    (t : ℂ) :
    Q.eval₂ (evalRingHom t) z=0 := by
  classical
  have he : ∀ᶠ w in 𝓝[≠] (u:ℂ),
      ∑ m∈Q.support,(Q.coeff m).eval w*Complex.exp (exponentialOrbitWeight a m*w)=0 := by
    filter_upwards [h] with w hw
    simpa only [polynomial_curve_orbit_evaluation,orbitCharacter_exponential] using hw
  rw [polynomial_curve_orbit_evaluation]
  exact exponential_polynomial_fiber_substitution u Q.support (exponentialOrbitWeight a)
    Q.coeff he (orbitCharacter z) (fun k _ l _ h => hz k l h) t

end Vienna08
