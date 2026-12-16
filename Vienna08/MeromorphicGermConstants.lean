module
public import Vienna08.RepeatedGermTranscendence
public import Vienna08.AlgebraicExtensionConstants

@[expose] public section

open Filter Set Differential
open scoped Topology

namespace Vienna08

/-- Constancy is an actual isolated-zero argument, including germs
represented by a function undefined analytically at the center itself. -/
theorem realMeromorphicGerm_constants {u : ℝ} (a : RealMeromorphicGerm u)
    (ha : a′ = 0) : ∃ c : ℝ, algebraMap ℝ (RealMeromorphicGerm u) c = a := by
  induction a using meromorphicGerm_induction with
  | h f hf =>
    have hz : deriv f =ᶠ[𝓝[≠] u] 0 := Germ.coe_eq.mp (show
      ((deriv f : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ) = ((0 : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ)
      from congrArg Subtype.val ha)
    have hE : {t | AnalyticAt ℝ f t ∧ deriv f t = 0} ∈ 𝓝[≠] u :=
      hf.eventually_analyticAt.and hz
    obtain ⟨ε,hε,hneigh⟩ := Metric.mem_nhdsWithin_iff.mp hE
    let I := Set.Ioo u (u+ε)
    have hI : ∀ t ∈ I, AnalyticAt ℝ f t ∧ deriv f t = 0 := by
      intro t ht
      change u < t ∧ t < u+ε at ht
      apply hneigh
      refine ⟨?_,ht.1.ne'⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2]
    let w := u+ε/2
    have hw : w ∈ I := by
      change u < u+ε/2 ∧ u+ε/2 < u+ε
      constructor <;> linarith
    let c := f w
    have hdf : DifferentiableOn ℝ f I := fun t ht => (hI t ht).1.differentiableAt.differentiableWithinAt
    have hC : ∀ t ∈ I, f t = c := fun t ht =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdf (fun t ht => (hI t ht).2) ht hw
    have hne : 𝓝[>] u ≤ 𝓝[≠] u := nhdsWithin_mono _ fun t ht => (show u < t from ht).ne'
    have hsmall : I ∈ 𝓝[>] u := by
      apply Metric.mem_nhdsWithin_iff.mpr
      refine ⟨ε,hε,?_⟩
      intro t ht
      have hlow : u < t := ht.2
      have hhigh := ht.1
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hlow)] at hhigh
      exact ⟨hlow,by linarith⟩
    have hfre : ∃ᶠ t in 𝓝[≠] u, (f-(fun _ : ℝ => c) : ℝ → ℝ) t = 0 :=
      (((show ∀ᶠ t in 𝓝[>] u, t ∈ I from hsmall).mono
        fun t ht => sub_eq_zero.mpr (hC t ht)).frequently).filter_mono hne
    have hg := (hf.sub (MeromorphicAt.const c u)).frequently_zero_iff_eventuallyEq_zero.mp hfre
    refine ⟨c,?_⟩
    change meromorphicGerm (fun _ => c) (MeromorphicAt.const c u) = meromorphicGerm f hf
    apply (meromorphicGerm_eq_iff _ _).mpr
    exact hg.mono fun t ht => (sub_eq_zero.mp ht).symm

end Vienna08
