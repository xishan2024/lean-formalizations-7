module
public import Vienna08.OptimizerComplexConstantField

@[expose] public section

open Filter Differential
open scoped Topology

namespace Vienna08

theorem analyticAt_real_re {f : ℝ → ℂ} {u : ℝ} (hf : AnalyticAt ℝ f u) :
    AnalyticAt ℝ (fun t => (f t).re) u :=
  AnalyticAt.comp (f := f) (x := u) (Complex.reCLM.analyticAt (f u)) hf

theorem analyticAt_real_im {f : ℝ → ℂ} {u : ℝ} (hf : AnalyticAt ℝ f u) :
    AnalyticAt ℝ (fun t => (f t).im) u :=
  AnalyticAt.comp (f := f) (x := u) (Complex.imCLM.analyticAt (f u)) hf

/-- Embed complex-valued real-analytic representatives using their
real and imaginary meromorphic germs and the chosen complex constants. -/
noncomputable def splitComplexAnalyticGerm {u : ℝ} (f : ℝ → ℂ) (hf : AnalyticAt ℝ f u) :
    AlgebraicGermField u :=
  algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u)
      (meromorphicGerm (fun t => (f t).re) (analyticAt_real_re hf).meromorphicAt) +
    algebraMap ℂ (AlgebraicGermField u) Complex.I *
      algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u)
        (meromorphicGerm (fun t => (f t).im) (analyticAt_real_im hf).meromorphicAt)

theorem splitComplexAnalyticGerm_sub {u : ℝ} {f g : ℝ → ℂ}
    (hf : AnalyticAt ℝ f u) (hg : AnalyticAt ℝ g u) :
    splitComplexAnalyticGerm (f-g) (hf.sub hg) =
      splitComplexAnalyticGerm f hf-splitComplexAnalyticGerm g hg := by
  have hre : meromorphicGerm (fun t => ((f-g) t).re) (analyticAt_real_re (hf.sub hg)).meromorphicAt =
      meromorphicGerm (fun t => (f t).re) (analyticAt_real_re hf).meromorphicAt -
        meromorphicGerm (fun t => (g t).re) (analyticAt_real_re hg).meromorphicAt := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t => Complex.sub_re (f t) (g t))
  have him : meromorphicGerm (fun t => ((f-g) t).im) (analyticAt_real_im (hf.sub hg)).meromorphicAt =
      meromorphicGerm (fun t => (f t).im) (analyticAt_real_im hf).meromorphicAt -
        meromorphicGerm (fun t => (g t).im) (analyticAt_real_im hg).meromorphicAt := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t => Complex.sub_im (f t) (g t))
  unfold splitComplexAnalyticGerm
  rw [hre,him,map_sub,map_sub]
  ring

theorem splitComplexAnalyticGerm_eq_zero_iff {u : ℝ} {f : ℝ → ℂ}
    (hf : AnalyticAt ℝ f u) :
    splitComplexAnalyticGerm f hf = 0 ↔ f =ᶠ[𝓝[≠] u] 0 := by
  let E := AlgebraicGermField u
  let j := algebraMap (RealMeromorphicGerm u) E
  let I := algebraMap ℂ E Complex.I
  let A := meromorphicGerm (fun t => (f t).re) (analyticAt_real_re hf).meromorphicAt
  let B := meromorphicGerm (fun t => (f t).im) (analyticAt_real_im hf).meromorphicAt
  change j A+I*j B=0 ↔ _
  constructor
  · intro h
    have hI : I^2 = -1 := by
      change (algebraMap ℂ E Complex.I)^2 = -1
      rw [← map_pow,Complex.I_sq,map_neg,map_one]
    have hA : j A = -(I*j B) := eq_neg_of_add_eq_zero_left h
    have hAB : A^2+B^2 = 0 := by
      apply j.injective
      rw [map_add,map_pow,map_pow,map_zero,hA,neg_sq,mul_pow,hI]
      ring
    have h' := Germ.coe_eq.mp (show
      ((((fun t => (f t).re) : ℝ → ℝ)^2+(fun t => (f t).im)^2) : Germ (𝓝[≠] u) ℝ) =
        ((0 : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ) from congrArg Subtype.val hAB)
    filter_upwards [h'] with t ht
    change (f t).re^2+(f t).im^2=0 at ht
    apply Complex.ext
    · change (f t).re = 0
      nlinarith [sq_nonneg (f t).im]
    · change (f t).im = 0
      nlinarith [sq_nonneg (f t).re]
  · intro h
    have hA : A = 0 := by
      apply Subtype.ext
      exact Germ.coe_eq.mpr (h.mono (fun _ ht => congrArg Complex.re ht))
    have hB : B = 0 := by
      apply Subtype.ext
      exact Germ.coe_eq.mpr (h.mono (fun _ ht => congrArg Complex.im ht))
    rw [hA,hB,map_zero,mul_zero,add_zero]

theorem splitComplexAnalyticGerm_eq_iff {u : ℝ} {f g : ℝ → ℂ}
    (hf : AnalyticAt ℝ f u) (hg : AnalyticAt ℝ g u) :
    splitComplexAnalyticGerm f hf = splitComplexAnalyticGerm g hg ↔ f =ᶠ[𝓝[≠] u] g := by
  rw [← sub_eq_zero,← splitComplexAnalyticGerm_sub hf hg,splitComplexAnalyticGerm_eq_zero_iff]
  exact ⟨fun h => h.mono fun _ ht => sub_eq_zero.mp ht,
    fun h => h.mono fun _ ht => sub_eq_zero.mpr ht⟩

theorem splitComplexAnalyticGerm_mul {u : ℝ} {f g : ℝ → ℂ}
    (hf : AnalyticAt ℝ f u) (hg : AnalyticAt ℝ g u) :
    splitComplexAnalyticGerm (f*g) (hf.mul hg) =
      splitComplexAnalyticGerm f hf * splitComplexAnalyticGerm g hg := by
  let Fre := meromorphicGerm (fun t => (f t).re) (analyticAt_real_re hf).meromorphicAt
  let Fim := meromorphicGerm (fun t => (f t).im) (analyticAt_real_im hf).meromorphicAt
  let Gre := meromorphicGerm (fun t => (g t).re) (analyticAt_real_re hg).meromorphicAt
  let Gim := meromorphicGerm (fun t => (g t).im) (analyticAt_real_im hg).meromorphicAt
  let j := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u)
  let I := algebraMap ℂ (AlgebraicGermField u) Complex.I
  have hre : meromorphicGerm (fun t => ((f*g) t).re)
      (analyticAt_real_re (hf.mul hg)).meromorphicAt = Fre*Gre-Fim*Gim := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t => Complex.mul_re (f t) (g t))
  have him : meromorphicGerm (fun t => ((f*g) t).im)
      (analyticAt_real_im (hf.mul hg)).meromorphicAt = Fre*Gim+Fim*Gre := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun t => Complex.mul_im (f t) (g t))
  unfold splitComplexAnalyticGerm
  rw [hre,him,map_sub,map_add,map_mul,map_mul,map_mul,map_mul]
  change j Fre*j Gre-j Fim*j Gim+I*(j Fre*j Gim+j Fim*j Gre) =
    (j Fre+I*j Fim)*(j Gre+I*j Gim)
  have hI : I^2 = -1 := by
    change (algebraMap ℂ (AlgebraicGermField u) Complex.I)^2 = -1
    rw [← map_pow,Complex.I_sq,map_neg,map_one]
  linear_combination -(j Fim*j Gim)*hI

theorem splitComplexAnalyticGerm_deriv {u : ℝ} {f : ℝ → ℂ} (hf : AnalyticAt ℝ f u) :
    (splitComplexAnalyticGerm f hf)′ = splitComplexAnalyticGerm (_root_.deriv f) hf.deriv := by
  let j := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u)
  have hre : (meromorphicGerm (fun t => (f t).re) (analyticAt_real_re hf).meromorphicAt)′ =
      meromorphicGerm (fun t => (_root_.deriv f t).re) (analyticAt_real_re hf.deriv).meromorphicAt := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hf.eventually_analyticAt] with t ht
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.differentiableAt.hasDerivAt).deriv
  have him : (meromorphicGerm (fun t => (f t).im) (analyticAt_real_im hf).meromorphicAt)′ =
      meromorphicGerm (fun t => (_root_.deriv f t).im) (analyticAt_real_im hf.deriv).meromorphicAt := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hf.eventually_analyticAt] with t ht
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht.differentiableAt.hasDerivAt).deriv
  unfold splitComplexAnalyticGerm
  rw [map_add,Derivation.leibniz,algebraicGerm_complex_constant_deriv,
    smul_eq_mul,smul_eq_mul,mul_zero,add_zero,DifferentialAlgebra.deriv_algebraMap,
    DifferentialAlgebra.deriv_algebraMap,hre,him]

theorem analyticAt_complex_restrict_real {f : ℂ → ℂ} {u : ℝ}
    (hf : AnalyticAt ℂ f (u : ℂ)) : AnalyticAt ℝ (fun t : ℝ => f (t : ℂ)) u :=
  hf.restrictScalars.comp (Complex.ofRealCLM.analyticAt u)

noncomputable def holomorphicGermEmbedding {u : ℝ} (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f (u : ℂ)) : AlgebraicGermField u :=
  splitComplexAnalyticGerm (fun t : ℝ => f (t : ℂ)) (analyticAt_complex_restrict_real hf)

theorem ofReal_tendsto_nhdsNE (u : ℝ) :
    Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] u) (𝓝[≠] (u : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  have hm : ∀ᶠ t in 𝓝[≠] u, t ∈ ({u}ᶜ : Set ℝ) := self_mem_nhdsWithin
  exact ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt,
    hm.mono fun t ht h => (show t ≠ u from ht) (Complex.ofReal_injective h)⟩

theorem holomorphicGermEmbedding_eq_iff {u : ℝ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (u : ℂ)) (hg : AnalyticAt ℂ g (u : ℂ)) :
    holomorphicGermEmbedding f hf = holomorphicGermEmbedding g hg ↔ f =ᶠ[𝓝[≠] (u : ℂ)] g := by
  unfold holomorphicGermEmbedding
  rw [splitComplexAnalyticGerm_eq_iff]
  constructor
  · intro hr
    have hfull : f =ᶠ[𝓝 (u : ℂ)] g := by
      apply (hf.frequently_eq_iff_eventually_eq hg).mp
      intro hh
      have hn := (ofReal_tendsto_nhdsNE u).eventually hh
      exact ((hr.and hn).mono fun _ h => h.2 h.1).exists.choose_spec
    exact hfull.filter_mono nhdsWithin_le_nhds
  · intro h
    exact (ofReal_tendsto_nhdsNE u).eventually h

theorem holomorphicGermEmbedding_mul {u : ℝ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (u : ℂ)) (hg : AnalyticAt ℂ g (u : ℂ)) :
    holomorphicGermEmbedding (f*g) (hf.mul hg) =
      holomorphicGermEmbedding f hf * holomorphicGermEmbedding g hg :=
  splitComplexAnalyticGerm_mul (analyticAt_complex_restrict_real hf) (analyticAt_complex_restrict_real hg)

theorem holomorphicGermEmbedding_deriv {u : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (u : ℂ)) :
    (holomorphicGermEmbedding f hf)′ = holomorphicGermEmbedding (_root_.deriv f) hf.deriv := by
  unfold holomorphicGermEmbedding
  rw [splitComplexAnalyticGerm_deriv,splitComplexAnalyticGerm_eq_iff]
  have h : ∀ᶠ z in 𝓝[≠] (u : ℂ), AnalyticAt ℂ f z :=
    eventually_nhdsWithin_of_eventually_nhds hf.eventually_analyticAt
  filter_upwards [(ofReal_tendsto_nhdsNE u).eventually h] with t ht
  have hReal : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have he := ht.differentiableAt.hasDerivAt.scomp t hReal
  simpa [Function.comp_def] using he.deriv

end Vienna08
