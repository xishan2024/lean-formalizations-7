module
public import Vienna08.RepeatedActualCurvePoint

@[expose] public section
open Set Filter Asymptotics
open scoped Topology
namespace Vienna08
set_option maxHeartbeats 900000

/-- Differentiate the optimized value of an affine-in-parameter family.
Continuity of the active slope suffices; no derivative of the optimizer
is used. The comparison is valid on a neighborhood of the base point. -/
theorem affineEnvelope_hasDerivAt {α : Type*} {D : Set α}
    (a b : α → ℝ) (z : ℝ → α) (t₀ : ℝ)
    (hm₀ : z t₀ ∈ D ∧ IsMaxOn (fun w => a w+t₀*b w) D (z t₀))
    (hm : ∀ᶠ t in 𝓝 t₀, z t ∈ D ∧ IsMaxOn (fun w => a w+t*b w) D (z t))
    (hslope : ContinuousAt (b ∘ z) t₀) :
    HasDerivAt (fun t => a (z t)+t*b (z t)) (b (z t₀)) t₀ := by
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε heps
  have hlim : Tendsto (fun t => |b (z t)-b (z t₀)|) (𝓝 t₀) (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,abs_zero] using
      (hslope.tendsto.sub_const (b (z t₀))).abs
  filter_upwards [hm,hlim.eventually (eventually_lt_nhds heps)] with t ht he
  have h₀ : a (z t) + t₀*b (z t) ≤ a (z t₀)+t₀*b (z t₀) := hm₀.2 ht.1
  have h₁ : a (z t₀) + t*b (z t₀) ≤ a (z t)+t*b (z t) := ht.2 hm₀.1
  have hlow : 0 ≤
      (a (z t)+t*b (z t)) - (a (z t₀)+t₀*b (z t₀)) - (t-t₀)*b (z t₀) := by linarith
  change ‖(a (z t)+t*b (z t)) - (a (z t₀)+t₀*b (z t₀)) -
    (t-t₀)*b (z t₀)‖ ≤ ε*‖t-t₀‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlow]
  calc
    _ ≤ (t-t₀)*(b (z t)-b (z t₀)) := by linarith
    _ ≤ |(t-t₀)*(b (z t)-b (z t₀))| := le_abs_self _
    _ ≤ ε*|t-t₀| := by
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right he.le (abs_nonneg _)

noncomputable def repeatedChartCore (x s : ℝ) : ℝ :=
  -Real.log 2 + repeatedScalarL (1/4) (1/2) 0 x s (repeatedRadius x s)/(1+1/4)

noncomputable def repeatedChartSlope (x s : ℝ) : ℝ :=
  s*repeatedLogH (repeatedRadius x s)/(1+1/4)

theorem repeatedChart_traceLog_affine {u x s : ℝ}
    (hx : 0 < x) (hxs : x^2+s^2 < 1) :
    traceLog (repeatedSpectrumFamily u) (rho x 0 x s) =
      repeatedChartCore x s + u*repeatedChartSlope x s := by
  have hr := repeatedRadius_pos (s := s) hx
  have hr1 := repeatedRadius_lt_one hx hxs
  rw [repeatedSpectrumFamily, repeated_traceLog_explicit (by norm_num) hx hr hr1
    (repeatedRadius_sq x s).symm]
  unfold repeatedChartCore repeatedChartSlope repeatedScalarL
  ring

theorem repeatedChartSlope_continuousAt {x s : ℝ} (hx : 0 < x) (hxs : x^2+s^2 < 1) :
    ContinuousAt (fun z : ℝ × ℝ => repeatedChartSlope z.1 z.2) (x,s) := by
  have hc : Continuous (fun z : ℝ × ℝ => repeatedRadius z.1 z.2) := by
    dsimp [repeatedRadius]
    fun_prop
  have hlog : ContinuousAt (fun z : ℝ × ℝ => repeatedLogH (repeatedRadius z.1 z.2)) (x,s) :=
    ContinuousAt.comp (f := fun z : ℝ × ℝ => repeatedRadius z.1 z.2) (x := (x,s))
      (repeatedLogH_hasDerivAt (repeatedRadius_pos (s := s) hx)
        (repeatedRadius_lt_one hx hxs)).continuousAt hc.continuousAt
  exact (continuous_snd.continuousAt.mul hlog).div_const _

/-- Equation (6) for any continuous selection of actual chart optimizers.
This does not assume differentiability of the chart coordinates. -/
theorem repeatedChartEnvelope_hasDerivAt {u : ℝ} {z : ℝ → ℝ × ℝ}
    (hc : ContinuousAt z u)
    (h₀ : z u ∈ repeatedOptimizerParameterDomain ∧
      IsMaxOn (fun w : ℝ × ℝ => traceLog (repeatedSpectrumFamily u) (rho w.1 0 w.1 w.2))
        repeatedOptimizerParameterDomain (z u))
    (hm : ∀ᶠ t in 𝓝 u, z t ∈ repeatedOptimizerParameterDomain ∧
      IsMaxOn (fun w : ℝ × ℝ => traceLog (repeatedSpectrumFamily t) (rho w.1 0 w.1 w.2))
        repeatedOptimizerParameterDomain (z t)) :
    HasDerivAt (fun t => traceLog (repeatedSpectrumFamily t) (rho (z t).1 0 (z t).1 (z t).2))
      (repeatedChartSlope (z u).1 (z u).2) u := by
  let a := fun w : ℝ × ℝ => repeatedChartCore w.1 w.2
  let b := fun w : ℝ × ℝ => repeatedChartSlope w.1 w.2
  have hE (t : ℝ) {w : ℝ × ℝ} (hw : w ∈ repeatedOptimizerParameterDomain) :
      traceLog (repeatedSpectrumFamily t) (rho w.1 0 w.1 w.2) = a w+t*b w :=
    repeatedChart_traceLog_affine hw.1 hw.2
  have hm' {t : ℝ} (h : z t ∈ repeatedOptimizerParameterDomain ∧
      IsMaxOn (fun w : ℝ × ℝ => traceLog (repeatedSpectrumFamily t) (rho w.1 0 w.1 w.2))
        repeatedOptimizerParameterDomain (z t)) :
      z t ∈ repeatedOptimizerParameterDomain ∧
        IsMaxOn (fun w => a w+t*b w) repeatedOptimizerParameterDomain (z t) := by
    refine ⟨h.1,fun w hw => ?_⟩
    have hq : traceLog (repeatedSpectrumFamily t) (rho w.1 0 w.1 w.2) ≤
      traceLog (repeatedSpectrumFamily t) (rho (z t).1 0 (z t).1 (z t).2) := h.2 hw
    rwa [hE t hw, hE t h.1] at hq
  have hcont : ContinuousAt (b ∘ z) u :=
    ContinuousAt.comp (f := z) (x := u) (repeatedChartSlope_continuousAt h₀.1.1 h₀.1.2) hc
  apply (affineEnvelope_hasDerivAt a b z u (hm' h₀) (hm.mono fun _ hw => hm' hw) hcont).congr_of_eventuallyEq
  exact hm.mono fun t ht => hE t ht.1

end Vienna08
