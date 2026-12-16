module
public import Vienna08.RepeatedMeromorphicGerm
public import Vienna08.TranscendentalLogObstruction
public import Vienna08.ParameterExchange

@[expose] public section

open Filter Polynomial Differential
open scoped Topology Differential RatFunc

namespace Vienna08

def realMeromorphicConst (u : ℝ) : ℝ →+* RealMeromorphicGerm u where
  toFun c := meromorphicGerm (fun _ => c) (MeromorphicAt.const c u)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance (u : ℝ) : Algebra ℝ (RealMeromorphicGerm u) :=
  (realMeromorphicConst u).toAlgebra

theorem deriv_realMeromorphicConst (u c : ℝ) :
    ((algebraMap ℝ (RealMeromorphicGerm u)) c)′ = 0 := by
  apply Subtype.ext
  change ((deriv (fun _ : ℝ => c) : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ) = 0
  rw [show deriv (fun _ : ℝ => c) = (0 : ℝ → ℝ) by ext x; simp]
  rfl

/-- At any point where the actual derivative is nonzero, its meromorphic
germ is nonzero, since the function is analytic in a neighborhood. -/
theorem repeatedMeromorphicY_deriv_ne_zero {u : ℝ} (hu : RepeatedParameter u)
    (hd : deriv repeatedOptimumY u ≠ 0) : (repeatedMeromorphicY hu)′ ≠ 0 := by
  intro he
  have he' := Germ.coe_eq.mp (show
    (deriv repeatedOptimumY : Germ (𝓝[≠] u) ℝ) =
      ((0 : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ) from congrArg Subtype.val he)
  have hc := (repeatedOptimumY_analyticAt hu).deriv.continuousAt
  have hn : ∀ᶠ t in 𝓝[≠] u, deriv repeatedOptimumY t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds (hc.eventually_ne hd :
    ∀ᶠ t in 𝓝 u, deriv repeatedOptimumY t ≠ 0)
  exact ((he'.and hn).mono fun t ht => ht.2 ht.1).exists.choose_spec

theorem repeatedOptimumY_exists_regular_point :
    ∃ u, RepeatedParameter u ∧ deriv repeatedOptimumY u ≠ 0 := by
  let S := {t | RepeatedParameter t}
  have ho : IsOpen S := isOpen_Ioo
  have hcon : IsPreconnected S := isPreconnected_Ioo
  have hpos : 0 < Real.sqrt 3 / 2 := by positivity
  let b := Real.sqrt 3 / 2
  have hb : 0 < b := hpos
  have h1 : b/3 ∈ S := by change 0 < b/3 ∧ b/3 < b; constructor <;> linarith
  have h2 : 2*b/3 ∈ S := by change 0 < 2*b/3 ∧ 2*b/3 < b; constructor <;> linarith
  have hne : b/3 ≠ 2*b/3 := by intro h; linarith
  by_contra! h
  have hd : DifferentiableOn ℝ repeatedOptimumY S := fun u hu =>
    (repeatedOptimumY_analyticAt hu).differentiableAt.differentiableWithinAt
  apply repeatedOptimumY_not_constant (S := S) (fun _ hx => hx) hcon ⟨_,h1,_,h2,hne⟩
  exact ⟨repeatedOptimumY (b/3), fun t ht =>
    ho.is_const_of_deriv_eq_zero hcon hd (fun r hr => h r hr) ht h1⟩

/-- Over constants in characteristic zero, an element with nonzero
derivative is transcendental; differentiate its separable minimal polynomial. -/
theorem transcendental_of_nonzero_const_deriv {K E : Type*} [Field K] [CharZero K]
    [Field E] [Algebra K E] [Differential E] {θ : E} (hθ : θ′ ≠ 0)
    (hc : ∀ c : K, ((algebraMap K E) c)′ = 0) : Transcendental K θ := by
  letI : Differential K := ⟨0⟩
  letI : DifferentialAlgebra K E := ⟨fun c => by rw [hc]; change 0 = algebraMap K E 0; rw [map_zero]⟩
  intro hA
  let P := minpoly K θ
  have hz : aeval θ P = 0 := minpoly.aeval K θ
  have hC : Differential.mapCoeffs P = 0 := by
    ext n
    rw [Differential.coeff_mapCoeffs,coeff_zero]
    rfl
  have hp := deriv_aeval_eq θ P
  rw [hz,Derivation.map_zero,hC,map_zero,zero_add] at hp
  exact (mul_ne_zero ((minpoly.irreducible hA.isIntegral).separable.aeval_derivative_ne_zero hz)
    hθ) hp.symm

/-- On the actual optimizer branch, Z is not algebraic over the rational
field with parameter Y. This is not yet the non-Liouvillian theorem. -/
theorem repeatedMeromorphic_Z_not_algebraic {u : ℝ} (hu : RepeatedParameter u)
    (hd : deriv repeatedOptimumY u ≠ 0) :
    ∃ ht : Transcendental ℝ (repeatedMeromorphicY hu),
      letI : Algebra (RatFunc ℝ) (RealMeromorphicGerm u) :=
        (evalTranscendentalRatFunc (repeatedMeromorphicY hu) ht).toRingHom.toAlgebra
      ¬ IsAlgebraic (RatFunc ℝ) (repeatedMeromorphicZ hu) := by
  have hn := repeatedMeromorphicY_deriv_ne_zero hu hd
  have ht := transcendental_of_nonzero_const_deriv hn (deriv_realMeromorphicConst u)
  exact ⟨ht,logDerivative_not_algebraic_over_parameter ht hn (deriv_realMeromorphicConst u)
    (repeatedMeromorphic_log_deriv hu)⟩

/-- At an ordinary point of the actual optimum, no singly generated
rational base can make both coordinates of the logarithmic pair algebraic. -/
theorem repeatedMeromorphic_pair_not_algebraic {u : ℝ} (hu : RepeatedParameter u)
    (hd : deriv repeatedOptimumY u ≠ 0) (w : RealMeromorphicGerm u) :
    ¬ (IsAlgebraic (Algebra.adjoin ℝ ({w} : Set (RealMeromorphicGerm u)))
      (repeatedMeromorphicY hu) ∧
      IsAlgebraic (Algebra.adjoin ℝ ({w} : Set (RealMeromorphicGerm u)))
      (repeatedMeromorphicZ hu)) := by
  rintro ⟨hy,hz⟩
  obtain ⟨ht,hno⟩ := repeatedMeromorphic_Z_not_algebraic hu hd
  have hz' := isAlgebraic_transfer_singleton ht hy hz
  have hz'' := IntermediateField.isAlgebraic_adjoin_iff.mpr hz'
  exact hno (isAlgebraic_ratFunc_of_adjoin ht hz'')

end Vienna08
