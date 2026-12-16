module
public import Vienna08.RealMeromorphicGerm
public import Vienna08.RepeatedAnalyticLogRelation

@[expose] public section

open Filter
open scoped Topology Differential

namespace Vienna08

noncomputable def repeatedMeromorphicY {u : ℝ} (hu : RepeatedParameter u) :
    RealMeromorphicGerm u :=
  meromorphicGerm repeatedOptimumY (repeatedOptimumY_analyticAt hu).meromorphicAt

noncomputable def repeatedMeromorphicZ {u : ℝ} (hu : RepeatedParameter u) :
    RealMeromorphicGerm u :=
  meromorphicGerm repeatedOptimumZlog (repeatedOptimumZlog_analyticAt hu).meromorphicAt

/-- The manuscript's logarithmic equation holds in the actual differential
field of local functions, not merely for abstract coordinates. -/
theorem repeatedMeromorphic_log_mul {u : ℝ} (hu : RepeatedParameter u) :
    (Differential.deriv (repeatedMeromorphicZ hu)) * repeatedMeromorphicY hu =
      Differential.deriv (repeatedMeromorphicY hu) := by
  apply Subtype.ext
  change ((deriv repeatedOptimumZlog * repeatedOptimumY : ℝ → ℝ) :
    Germ (𝓝[≠] u) ℝ) = (deriv repeatedOptimumY : ℝ → ℝ)
  apply Germ.coe_eq.mpr
  have hopen : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  have h : ∀ᶠ t in 𝓝[≠] u, RepeatedParameter t :=
    eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hu)
  filter_upwards [h] with t ht
  change deriv repeatedOptimumZlog t * repeatedOptimumY t = deriv repeatedOptimumY t
  rw [(repeatedOptimumZlog_hasDerivAt ht).deriv,div_mul_cancel₀ _ (repeatedOptimumY_pos ht).ne']

theorem repeatedMeromorphicY_ne_zero {u : ℝ} (hu : RepeatedParameter u) :
    repeatedMeromorphicY hu ≠ 0 := by
  intro he
  have he' := Germ.coe_eq.mp (show
    (repeatedOptimumY : Germ (𝓝[≠] u) ℝ) = ((0 : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ)
    from congrArg Subtype.val he)
  have hopen : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  have h : ∀ᶠ t in 𝓝[≠] u, RepeatedParameter t :=
    eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hu)
  have hb : ∀ᶠ t in 𝓝[≠] u, False :=
    (h.and he').mono fun t ht => (repeatedOptimumY_pos ht.1).ne' ht.2
  exact hb.exists.choose_spec

theorem repeatedMeromorphic_log_deriv {u : ℝ} (hu : RepeatedParameter u) :
    Differential.deriv (repeatedMeromorphicZ hu) =
      Differential.deriv (repeatedMeromorphicY hu) / repeatedMeromorphicY hu :=
  (eq_div_iff (repeatedMeromorphicY_ne_zero hu)).mpr (repeatedMeromorphic_log_mul hu)

end Vienna08
