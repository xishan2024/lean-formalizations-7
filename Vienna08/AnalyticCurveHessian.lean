module
public import Vienna08.RepeatedAffineHessian
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open Filter
open scoped Topology

namespace Vienna08

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Decompose a second derivative along a curved path into its straight
directional curvature and the acceleration term. -/
theorem analytic_curve_second {f : E → ℝ} {g : ℝ → E} {a : ℝ} {v w : E}
    (hf : AnalyticAt ℝ f (g a)) (hg : AnalyticAt ℝ g a)
    (hv : HasDerivAt g v a) (hw : HasDerivAt (deriv g) w a) :
    HasDerivAt (deriv (f ∘ g))
      ((fderiv ℝ (fderiv ℝ f) (g a) v) v + fderiv ℝ f (g a) w) a := by
  have he : deriv (f ∘ g) =ᶠ[𝓝 a] fun t => fderiv ℝ f (g t) (deriv g t) := by
    filter_upwards [hg.continuousAt.tendsto hf.eventually_analyticAt,hg.eventually_analyticAt] with t hft hgt
    exact fderiv_comp_deriv t hft.differentiableAt hgt.differentiableAt
  have hD := hf.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt a hv
  have h := hD.clm_apply hw
  rw [hv.deriv] at h
  exact h.congr_of_eventuallyEq he

theorem analytic_line_has_second {f : E → ℝ} {a v : E}
    (hf : AnalyticAt ℝ f a) :
    HasDerivAt (deriv (fun t : ℝ => f (a+t • v)))
      ((fderiv ℝ (fderiv ℝ f) a v) v) 0 := by
  let g : ℝ → E := fun t => a+t • v
  have hg0 : g 0=a := by simp [g]
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hv (t : ℝ) : HasDerivAt g v t := by
    simpa only [g,id_eq,one_smul] using
      (((hasDerivAt_id t).smul_const v).const_add a)
  have hw : HasDerivAt (deriv g) 0 0 := by
    have he : deriv g = fun _ => v := funext (fun t => (hv t).deriv)
    rw [he]
    exact hasDerivAt_const 0 v
  have hh := analytic_curve_second (hg0.symm ▸ hf) hg (hv 0) hw
  simpa only [hg0,map_zero,add_zero,Function.comp_def,g] using hh

end Vienna08
