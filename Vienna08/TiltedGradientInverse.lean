module

public import Vienna08.TiltedGradientDerivative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

open Filter Matrix Set
open scoped ComplexOrder Topology

namespace Vienna08

noncomputable def tiltedGradientInverse {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (y : Coord) : strictDomain pauliBasis :=
  Classical.choose ((tiltedGradient_bijective hρ ht).2 y)

theorem tiltedGradient_apply_inverse {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (y : Coord) :
    tiltedGradient ρ t (tiltedGradientInverse hρ ht y).1 = y :=
  Classical.choose_spec ((tiltedGradient_bijective hρ ht).2 y)

theorem tiltedGradientInverse_apply_gradient {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (q : strictDomain pauliBasis) :
    tiltedGradientInverse hρ ht (tiltedGradient ρ t q.1) = q :=
  (tiltedGradient_bijective hρ ht).1 (tiltedGradient_apply_inverse hρ ht _)

noncomputable def tiltedHessianEquiv {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    Coord ≃L[ℝ] Coord := by
  let F := (tiltedHessianCLM ρ t q).toLinearMap
  have hi : Function.Injective F := by
    intro v w h
    apply tiltedHessianLinear_injective hρ ht hq
    change tiltedHessianCLM ρ t q v = tiltedHessianCLM ρ t q w at h
    rwa [coe_tiltedHessianCLM ρ t hq, coe_tiltedHessianCLM ρ t hq] at h
  exact LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective F ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩)

theorem coe_tiltedHessianEquiv {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    (tiltedHessianEquiv hρ ht hq : Coord →L[ℝ] Coord) = tiltedHessianCLM ρ t q := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem contDiffOn_tiltedGradient (ρ : Operator) (t : ℝ) :
    ContDiffOn ℝ 1 (tiltedGradient ρ t) (strictDomain pauliBasis) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen strictPauliDomain_open, contDiffOn_zero]
  refine ⟨fun q hq => (hasStrictFDerivAt_tiltedGradient ρ t hq).hasFDerivAt.differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have hc : ContinuousOn (tiltedHessianCLM ρ t) (strictDomain pauliBasis) :=
    fun q hq => (continuousAt_tiltedHessianCLM ρ t hq).continuousWithinAt
  apply hc.congr
  intro q hq
  exact (hasStrictFDerivAt_tiltedGradient ρ t hq).hasFDerivAt.fderiv

theorem contDiff_tiltedGradientInverse {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 1 (fun y => (tiltedGradientInverse hρ ht y).1) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let q := tiltedGradientInverse hρ ht y
  have hy : tiltedGradient ρ t q.1 = y := tiltedGradient_apply_inverse hρ ht y
  rw [← hy]
  let e := tiltedHessianEquiv hρ ht q.2
  have hf : ContDiffAt ℝ 1 (tiltedGradient ρ t) q.1 :=
    (contDiffOn_tiltedGradient ρ t).contDiffAt (strictPauliDomain_open.mem_nhds q.2)
  have hd : HasFDerivAt (tiltedGradient ρ t) (e : Coord →L[ℝ] Coord) q.1 := by
    rw [coe_tiltedHessianEquiv hρ ht q.2]
    exact (hasStrictFDerivAt_tiltedGradient ρ t q.2).hasFDerivAt
  have hleft : ∀ᶠ x in 𝓝 q.1,
      (tiltedGradientInverse hρ ht (tiltedGradient ρ t x)).1 = x := by
    filter_upwards [strictPauliDomain_open.mem_nhds q.2] with x hx
    exact congrArg Subtype.val (tiltedGradientInverse_apply_gradient hρ ht ⟨x,hx⟩)
  have hn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  exact (hf.to_localInverse hd hn).congr_of_eventuallyEq
    ((hf.hasStrictFDerivAt' hd hn).localInverse_unique hleft)

end Vienna08
