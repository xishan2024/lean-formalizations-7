module
public import Vienna08.DistinctEigenfunctions
public import Vienna08.ComplexAnalyticGermRealRestriction

@[expose] public section

open Differential Filter
open scoped Topology RatFunc Differential

namespace Vienna08
set_option maxHeartbeats 2100000

theorem holomorphicGermEmbedding_const (u : ℝ) (c : ℂ) :
    holomorphicGermEmbedding (u:=u) (fun _ => c) analyticAt_const =
      algebraMap ℂ (AlgebraicGermField u) c := by
  let G := AlgebraicGermField u
  have h1 : algebraMap (RealMeromorphicGerm u) G
      (meromorphicGerm (fun _ => c.re) (MeromorphicAt.const _ u)) =
      algebraMap ℝ G c.re := by
    rw [IsScalarTower.algebraMap_apply ℝ (RealMeromorphicGerm u) G]
    rfl
  have h2 : algebraMap (RealMeromorphicGerm u) G
      (meromorphicGerm (fun _ => c.im) (MeromorphicAt.const _ u)) =
      algebraMap ℝ G c.im := by
    rw [IsScalarTower.algebraMap_apply ℝ (RealMeromorphicGerm u) G]
    rfl
  unfold holomorphicGermEmbedding splitComplexAnalyticGerm
  rw [h1,h2,IsScalarTower.algebraMap_apply ℝ ℂ G,
    IsScalarTower.algebraMap_apply ℝ ℂ G,← map_mul,← map_add]
  congr 1
  change (c.re:ℂ)+Complex.I*(c.im:ℂ)=c
  rw [mul_comm Complex.I]
  exact Complex.re_add_im c

theorem holomorphicExp_analyticAt (u : ℝ) (a : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => Complex.exp (a*z)) (u:ℂ) := by
  apply AnalyticAt.comp (f := fun z : ℂ => a*z) (x := (u:ℂ))
  · rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_analytic _
  · exact analyticAt_const.mul analyticAt_id

noncomputable def holomorphicExpGerm (u : ℝ) (a : ℂ) : AlgebraicGermField u :=
  holomorphicGermEmbedding (fun z : ℂ => Complex.exp (a*z)) (holomorphicExp_analyticAt u a)

theorem holomorphicExpGerm_ne_zero (u : ℝ) (a : ℂ) : holomorphicExpGerm u a ≠ 0 := by
  intro he
  unfold holomorphicExpGerm holomorphicGermEmbedding at he
  have h := (splitComplexAnalyticGerm_eq_zero_iff
    (analyticAt_complex_restrict_real (holomorphicExp_analyticAt u a))).mp he
  exact (h.mono (fun t ht => Complex.exp_ne_zero _ ht)).exists.choose_spec

theorem holomorphicExpGerm_deriv (u : ℝ) (a : ℂ) :
    (holomorphicExpGerm u a)′ = algebraMap ℂ (AlgebraicGermField u) a * holomorphicExpGerm u a := by
  have ha := holomorphicExp_analyticAt u a
  unfold holomorphicExpGerm
  rw [holomorphicGermEmbedding_deriv,
    ← holomorphicGermEmbedding_const u a,
    ← holomorphicGermEmbedding_mul (hf:=analyticAt_const) ha]
  apply (holomorphicGermEmbedding_eq_iff _ _).mpr
  apply Eventually.of_forall
  intro z
  have hz := (Complex.hasDerivAt_exp (a*z)).comp z ((hasDerivAt_id z).const_mul a)
  change deriv (fun w : ℂ => Complex.exp (a*w)) z = a*Complex.exp (a*z)
  simpa only [Function.comp_def,id_eq,mul_one,mul_comm] using hz.deriv

/-- Independence of the genuinely holomorphic exponentials on the actual
germ field, over the rational coefficient field with complex constants. -/
theorem holomorphicExpGerms_rational_independent_finset (u : ℝ)
    {ι : Type*} (a : ι → ℂ) (ha : Function.Injective a)
    (s : Finset ι) (c : ι → RatFunc ℂ) :
    let T := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u) (realParameterGerm u)
    let e := evalTranscendentalRatFunc T (algebraicGerm_parameter_transcendental u)
    (∑ i ∈ s, e (c i)*holomorphicExpGerm u (a i))=0 → ∀ i∈s,c i=0 := by
  let E := AlgebraicGermField u
  let T := algebraMap (RealMeromorphicGerm u) E (realParameterGerm u)
  have hT : Transcendental ℂ T := algebraicGerm_parameter_transcendental u
  let e := evalTranscendentalRatFunc T hT
  letI : Algebra (RatFunc ℂ) E := e.toRingHom.toAlgebra
  letI : Differential (RatFunc ℂ) := ⟨rationalParamDerivation ℂ⟩
  have hTv : T′=1 := by
    change ((algebraMap (RealMeromorphicGerm u) E) (realParameterGerm u))′=1
    rw [DifferentialAlgebra.deriv_algebraMap,realParameterGerm_deriv,map_one]
  have hDAlg : DifferentialAlgebra (RatFunc ℂ) E :=
    ⟨evalTranscendentalRatFunc_derivative hT hTv (algebraicGerm_complex_constant_deriv u)⟩
  have hf (i : ι) : (holomorphicExpGerm u (a i))′ =
      algebraMap (RatFunc ℂ) E (algebraMap ℂ (RatFunc ℂ) (a i))*holomorphicExpGerm u (a i) := by
    rw [holomorphicExpGerm_deriv]
    congr 1
    exact (e.commutes _).symm
  change (∑ i ∈ s, e (c i)*holomorphicExpGerm u (a i))=0 → ∀ i∈s,c i=0
  intro hp
  exact rational_exponential_polynomial_independent hDAlg a ha _ (fun i => holomorphicExpGerm_ne_zero u (a i))
    hf s c hp

end Vienna08
