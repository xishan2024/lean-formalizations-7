module
public import Vienna08.RepeatedGermTranscendence
public import Vienna08.RepeatedRationalElimination

@[expose] public section

open Filter
open scoped Topology Differential

namespace Vienna08

theorem meromorphicGerm_div {u : ℝ} {f g : ℝ → ℝ} (hf : MeromorphicAt f u)
    (hg : MeromorphicAt g u) (hn : ∀ᶠ t in 𝓝[≠] u, g t ≠ 0) :
    meromorphicGerm (f/g) (hf.div hg) = meromorphicGerm f hf / meromorphicGerm g hg := by
  have hng : meromorphicGerm g hg ≠ 0 := by
    intro h
    have hh := Germ.coe_eq.mp (show (g : Germ (𝓝[≠] u) ℝ) =
      ((0 : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ) from congrArg Subtype.val h)
    exact ((hh.and hn).mono fun _ ht => ht.2 ht.1).exists.choose_spec
  apply (eq_div_iff hng).mpr
  apply Subtype.ext
  change (((f/g)*g : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ) = (f : Germ (𝓝[≠] u) ℝ)
  exact Germ.coe_eq.mpr (hn.mono fun _ ht => div_mul_cancel₀ _ ht)

noncomputable def repeatedMeromorphicX {u : ℝ} (hu : RepeatedParameter u) :
    RealMeromorphicGerm u :=
  meromorphicGerm (fun t => (repeatedOptimumZ t).1)
    ((analyticAt_fst.comp (repeatedOptimumZ_analyticAt hu)).meromorphicAt)

noncomputable def repeatedMeromorphicS {u : ℝ} (hu : RepeatedParameter u) :
    RealMeromorphicGerm u :=
  meromorphicGerm (fun t => (repeatedOptimumZ t).2)
    ((analyticAt_snd.comp (repeatedOptimumZ_analyticAt hu)).meromorphicAt)

noncomputable def repeatedMeromorphicR {u : ℝ} (hu : RepeatedParameter u) :
    RealMeromorphicGerm u :=
  meromorphicGerm repeatedOptimumRadius (repeatedOptimumRadius_analyticAt hu).meromorphicAt

def realParameterGerm (u : ℝ) : RealMeromorphicGerm u :=
  meromorphicGerm id analyticAt_id.meromorphicAt

theorem repeatedMeromorphicR_sq {u : ℝ} (hu : RepeatedParameter u) :
    repeatedMeromorphicR hu ^ 2 = repeatedMeromorphicX hu ^ 2 + repeatedMeromorphicS hu ^ 2 := by
  apply Subtype.ext
  change ((repeatedOptimumRadius ^ 2 : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ) =
    ((((fun t => (repeatedOptimumZ t).1) ^ 2 +
      (fun t => (repeatedOptimumZ t).2) ^ 2) : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ)
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun t => (repeatedRadius_sq _ _).trans (add_comm _ _)

theorem repeatedMeromorphicY_formula {u : ℝ} (hu : RepeatedParameter u) :
    repeatedMeromorphicY hu = (1+repeatedMeromorphicR hu)/(1-repeatedMeromorphicR hu) := by
  have hr := (repeatedOptimumRadius_analyticAt hu).meromorphicAt
  have hc := MeromorphicAt.const (1 : ℝ) u
  have hn : ∀ᶠ t in 𝓝[≠] u, (1-repeatedOptimumRadius : ℝ → ℝ) t ≠ 0 := by
    have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
    exact (eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hu)).mono fun t ht =>
      sub_ne_zero.mpr (ne_of_gt (repeatedOptimumRadius_range ht).2)
  exact meromorphicGerm_div (hc.add hr) (hc.sub hr) hn

theorem repeatedMeromorphicZ_formula {u : ℝ} (hu : RepeatedParameter u) :
    let x := repeatedMeromorphicX hu
    let s := repeatedMeromorphicS hu
    let r := repeatedMeromorphicR hu
    let t := realParameterGerm u
    let p := algebraMap ℝ (RealMeromorphicGerm u) (1/4)
    let v := algebraMap ℝ (RealMeromorphicGerm u) (1/2)
    repeatedMeromorphicZ hu = 2*r*s*(x-p)/(x*(1+x)*(v*s-t*x)) := by
  let x : ℝ → ℝ := fun t => (repeatedOptimumZ t).1
  let s : ℝ → ℝ := fun t => (repeatedOptimumZ t).2
  let r := repeatedOptimumRadius
  let p : ℝ → ℝ := fun _ => 1/4
  let v : ℝ → ℝ := fun _ => 1/2
  have hx : MeromorphicAt x u := (analyticAt_fst.comp (repeatedOptimumZ_analyticAt hu)).meromorphicAt
  have hs : MeromorphicAt s u := (analyticAt_snd.comp (repeatedOptimumZ_analyticAt hu)).meromorphicAt
  have hr : MeromorphicAt r u := (repeatedOptimumRadius_analyticAt hu).meromorphicAt
  have hp : MeromorphicAt p u := MeromorphicAt.const _ _
  have hv : MeromorphicAt v u := MeromorphicAt.const _ _
  have ht : MeromorphicAt (id : ℝ → ℝ) u := analyticAt_id.meromorphicAt
  have hn : ∀ᶠ t in 𝓝[≠] u, (x*(1+x)*(v*s-(id : ℝ → ℝ)*x)) t ≠ 0 := by
    have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hu)] with t hT
    obtain ⟨hmem,hmin⟩ := repeatedOptimizer_spec hT
    obtain ⟨xx,ss,rr,hdom,hq,_,_,_,_,_,hden,_,_⟩ := repeated_optimum_curvePoint hT hmem hmin
    have hZ : repeatedOptimumZ t = (xx,ss) := by
      unfold repeatedOptimumZ
      rw [hq,repeatedChartCoordinates_rho hdom.1]
    change (repeatedOptimumZ t).1 * (1+(repeatedOptimumZ t).1) *
      ((1/2)*(repeatedOptimumZ t).2-t*(repeatedOptimumZ t).1) ≠ 0
    rw [hZ]
    exact mul_ne_zero (mul_ne_zero hdom.1.ne' (by linarith [hdom.1])) hden
  exact meromorphicGerm_div
      ((((MeromorphicAt.const 2 u).mul hr).mul hs).mul (hx.sub hp))
      ((hx.mul ((MeromorphicAt.const 1 u).add hx)).mul ((hv.mul hs).sub (ht.mul hx))) hn

/-- The actual optimizer coordinates cannot both be algebraic over the
input germ. This proves the algebraic obstruction, not the later
Liouvillian and linear-system exclusions. -/
theorem repeatedOptimizer_not_algebraic_over_input {u : ℝ} (hu : RepeatedParameter u)
    (hd : deriv repeatedOptimumY u ≠ 0) :
    let K := Algebra.adjoin ℝ ({realParameterGerm u} : Set (RealMeromorphicGerm u))
    ¬ (IsAlgebraic K (repeatedMeromorphicX hu) ∧ IsAlgebraic K (repeatedMeromorphicS hu)) := by
  let K := Algebra.adjoin ℝ ({realParameterGerm u} : Set (RealMeromorphicGerm u))
  change ¬ (IsAlgebraic K (repeatedMeromorphicX hu) ∧ IsAlgebraic K (repeatedMeromorphicS hu))
  rintro ⟨hx,hs⟩
  have hr : IsAlgebraic K (repeatedMeromorphicR hu) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [repeatedMeromorphicR_sq]
    exact (hx.pow 2).add (hs.pow 2)
  have ht : IsAlgebraic K (realParameterGerm u) :=
    isAlgebraic_algebraMap (⟨realParameterGerm u,Algebra.subset_adjoin (Set.mem_singleton _)⟩ : K)
  have hc (c : ℝ) : IsAlgebraic K (algebraMap ℝ (RealMeromorphicGerm u) c) :=
    isAlgebraic_algebraMap (algebraMap ℝ K c)
  apply repeatedMeromorphic_pair_not_algebraic hu hd (realParameterGerm u)
  constructor
  · rw [repeatedMeromorphicY_formula,div_eq_mul_inv]
    exact (isAlgebraic_one.add hr).mul (isAlgebraic_one.sub hr).inv
  · rw [repeatedMeromorphicZ_formula,div_eq_mul_inv]
    have h2 : IsAlgebraic K (2 : RealMeromorphicGerm u) := by rw [← one_add_one_eq_two]; exact isAlgebraic_one.add isAlgebraic_one
    exact (((h2.mul hr).mul hs).mul (hx.sub (hc (1/4)))).mul
      ((hx.mul (isAlgebraic_one.add hx)).mul (((hc (1/2)).mul hs).sub (ht.mul hx))).inv

end Vienna08
