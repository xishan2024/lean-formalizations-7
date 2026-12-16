module
public import Vienna08.SimpleActualAnalytic
public import Vienna08.OptimizerComplexConstantField

@[expose] public section

open Filter Differential Set
open scoped Topology Differential RatFunc

namespace Vienna08

theorem simpleOptimumY_not_constant {S : Set ℝ} (hcon : IsPreconnected S)
    (hn : S.Nontrivial) (hS : ∀ u ∈ S, SimpleParameter u) :
    ¬ ∃ y, ∀ u ∈ S, simpleOptimumY u=y := by
  rintro ⟨y,hy⟩
  obtain ⟨a,ha⟩ := hn.nonempty
  have h₁ := (simpleOptimumRaw_phi_and_stationarity (hS a ha)).2.2.2.2.1
  have hn₁ := (sub_pos.mpr h₁).ne'
  apply simpleOptimumRadius_not_constant hcon hn hS
  refine ⟨simpleOptimumRadius a,?_⟩
  intro b hb
  have h₂ := (simpleOptimumRaw_phi_and_stationarity (hS b hb)).2.2.2.2.1
  have hn₂ := (sub_pos.mpr h₂).ne'
  have hh := (hy b hb).trans (hy a ha).symm
  change (1+simpleOptimumRadius b)/(1-simpleOptimumRadius b) =
      (1+simpleOptimumRadius a)/(1-simpleOptimumRadius a) at hh
  have he := (div_eq_div_iff hn₂ hn₁).mp hh
  linear_combination he/2

theorem simpleOptimumY_regular_in_interval {a b : ℝ} (hab : a<b)
    (hS : ∀ u ∈ Ioo a b, SimpleParameter u) :
    ∃ u ∈ Ioo a b, deriv simpleOptimumY u ≠ 0 := by
  let S := Ioo a b
  let c := (2*a+b)/3
  let d := (a+2*b)/3
  have hc : c ∈ S := by change a<c ∧ c<b; dsimp [c]; constructor <;> linarith
  have hd : d ∈ S := by change a<d ∧ d<b; dsimp [d]; constructor <;> linarith
  have hn : S.Nontrivial := ⟨c,hc,d,hd,by dsimp [c,d]; intro h; linarith⟩
  by_contra! h
  have hdiff : DifferentiableOn ℝ simpleOptimumY S := fun t ht =>
    (simpleOptimumY_analyticAt (hS t ht)).differentiableAt.differentiableWithinAt
  apply simpleOptimumY_not_constant isPreconnected_Ioo hn hS
  exact ⟨simpleOptimumY c,fun t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff (fun r hr => h r hr) ht hc⟩

theorem simpleMeromorphicY_ne_zero {u : ℝ} (hu : SimpleParameter u) :
    simpleMeromorphicY hu ≠ 0 := by
  intro he
  have he' := Germ.coe_eq.mp (show
    (simpleOptimumY : Germ (𝓝[≠] u) ℝ) = ((0 : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ)
    from congrArg Subtype.val he)
  have hopen : IsOpen {t | SimpleParameter t} := isOpen_Ioo
  have h : ∀ᶠ t in 𝓝[≠] u, SimpleParameter t :=
    eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hu)
  have hb : ∀ᶠ t in 𝓝[≠] u, False :=
    (h.and he').mono fun t ht => (simpleOptimumY_pos ht.1).ne' ht.2
  exact hb.exists.choose_spec

theorem simpleMeromorphic_log_deriv {u : ℝ} (hu : SimpleParameter u) :
    Differential.deriv (simpleMeromorphicZ hu) =
      Differential.deriv (simpleMeromorphicY hu)/simpleMeromorphicY hu :=
  (eq_div_iff (simpleMeromorphicY_ne_zero hu)).mpr (simpleMeromorphic_log_deriv_mul hu)

theorem simpleMeromorphicY_deriv_ne_zero {u : ℝ} (hu : SimpleParameter u)
    (hd : deriv simpleOptimumY u ≠ 0) : (simpleMeromorphicY hu)′ ≠ 0 := by
  intro he
  have he' := Germ.coe_eq.mp (show
    (deriv simpleOptimumY : Germ (𝓝[≠] u) ℝ) =
      ((0 : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ) from congrArg Subtype.val he)
  have hc := (simpleOptimumY_analyticAt hu).deriv.continuousAt
  have hn : ∀ᶠ t in 𝓝[≠] u, deriv simpleOptimumY t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds (hc.eventually_ne hd :
    ∀ᶠ t in 𝓝 u, deriv simpleOptimumY t ≠ 0)
  exact ((he'.and hn).mono fun t ht => ht.2 ht.1).exists.choose_spec

theorem simpleMeromorphic_Z_not_algebraic {u : ℝ} (hu : SimpleParameter u)
    (hd : deriv simpleOptimumY u ≠ 0) :
    ∃ ht : Transcendental ℝ (simpleMeromorphicY hu),
      letI : Algebra (RatFunc ℝ) (RealMeromorphicGerm u) :=
        (evalTranscendentalRatFunc (simpleMeromorphicY hu) ht).toRingHom.toAlgebra
      ¬ IsAlgebraic (RatFunc ℝ) (simpleMeromorphicZ hu) := by
  have hn := simpleMeromorphicY_deriv_ne_zero hu hd
  have ht := transcendental_of_nonzero_const_deriv hn (deriv_realMeromorphicConst u)
  exact ⟨ht,logDerivative_not_algebraic_over_parameter ht hn (deriv_realMeromorphicConst u)
    (simpleMeromorphic_log_deriv hu)⟩

theorem simpleMeromorphic_pair_not_algebraic {u : ℝ} (hu : SimpleParameter u)
    (hd : deriv simpleOptimumY u ≠ 0) (w : RealMeromorphicGerm u) :
    ¬ (IsAlgebraic (Algebra.adjoin ℝ ({w} : Set (RealMeromorphicGerm u)))
      (simpleMeromorphicY hu) ∧
      IsAlgebraic (Algebra.adjoin ℝ ({w} : Set (RealMeromorphicGerm u)))
      (simpleMeromorphicZ hu)) := by
  rintro ⟨hy,hz⟩
  obtain ⟨ht,hno⟩ := simpleMeromorphic_Z_not_algebraic hu hd
  have hz' := isAlgebraic_transfer_singleton ht hy hz
  have hz'' := IntermediateField.isAlgebraic_adjoin_iff.mpr hz'
  exact hno (isAlgebraic_ratFunc_of_adjoin ht hz'')

end Vienna08
