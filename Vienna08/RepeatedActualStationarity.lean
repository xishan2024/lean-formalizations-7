module
public import Vienna08.RepeatedTraceFormula
public import Vienna08.RepeatedStationarity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
open Set Filter
open scoped Topology
namespace Vienna08
set_option maxHeartbeats 1100000

theorem repeatedLogH_hasDerivAt {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt repeatedLogH ((1/(1-r^2)-repeatedLogH r)/r) r := by
  have hp : 1+r ≠ 0 := by linarith
  have hm : 1-r ≠ 0 := by linarith
  have hpp := ((hasDerivAt_id r).const_add 1).log hp
  have hmm := ((hasDerivAt_id r).const_sub 1).log hm
  have htwo := (hasDerivAt_id r).const_mul 2
  have hh := (hpp.sub hmm).div htwo (mul_ne_zero (by norm_num) hr.ne')
  convert hh using 1
  · funext y
    simp [repeatedLogH, Pi.sub_apply,Pi.div_apply,mul_comm]
  · simp only [id_eq,Pi.sub_apply,mul_one]
    unfold repeatedLogH
    have hq : 1-r^2 ≠ 0 := by
      rw [show 1-r^2=(1+r)*(1-r) by ring]
      exact mul_ne_zero hp hm
    field_simp [hr.ne',hp,hm,hq]
    ring

noncomputable def repeatedLDerivative (p v u x s r X S R : ℝ) : ℝ :=
  -(r*R)/(1-r^2) +
    (v*X+u*S)*repeatedLogH r +
    (v*x+u*s)*((1/(1-r^2)-repeatedLogH r)/r*R) +
    p*X/x-(1+p)*X/(1+x)

theorem repeatedScalarL_hasDerivAt {p v u t X S R : ℝ} {x s r : ℝ → ℝ}
    (hx : 0 < x t) (hr : 0 < r t) (hr1 : r t < 1)
    (hxD : HasDerivAt x X t) (hsD : HasDerivAt s S t) (hrD : HasDerivAt r R t) :
    HasDerivAt (fun k => repeatedScalarL p v u (x k) (s k) (r k))
      (repeatedLDerivative p v u (x t) (s t) (r t) X S R) t := by
  have hq : 1-(r t)^2 ≠ 0 := by nlinarith [sq_nonneg (1-r t)]
  have h₁ := ((((hrD.pow 2).const_sub 1).log hq).const_mul (1/2 : ℝ))
  have h₂ := ((hxD.const_mul v).add (hsD.const_mul u)).mul
    ((repeatedLogH_hasDerivAt hr hr1).comp t hrD)
  have h₃ := (hxD.log hx.ne').const_mul p
  have h₄ := ((hxD.const_add 1).log (by linarith : 1+x t ≠ 0)).const_mul (1+p)
  have h := ((h₁.add h₂).add h₃).sub h₄
  convert h using 1
  · rfl
  · unfold repeatedLDerivative
    simp only [Function.comp_apply,Pi.add_apply,Pi.pow_apply]
    ring

noncomputable def repeatedRadius (x s : ℝ) : ℝ := Real.sqrt (s^2+x^2)

theorem repeatedRadius_pos {x s : ℝ} (hx : 0 < x) : 0 < repeatedRadius x s :=
  Real.sqrt_pos.2 (by positivity : 0 < s^2+x^2)

theorem repeatedRadius_sq (x s : ℝ) : (repeatedRadius x s)^2 = s^2+x^2 :=
  Real.sq_sqrt (by positivity)

theorem repeatedRadius_lt_one {x s : ℝ} (hx : 0 < x) (h : x^2+s^2 < 1) :
    repeatedRadius x s < 1 := by
  have hp := repeatedRadius_pos (s := s) hx
  have hs := repeatedRadius_sq x s
  nlinarith

theorem repeatedRadius_line_deriv {x s : ℝ} (hx : 0 < x) (X S : ℝ) :
    HasDerivAt (fun t : ℝ => repeatedRadius (x+t*X) (s+t*S))
      ((x*X+s*S)/repeatedRadius x s) 0 := by
  have h₁ := (((hasDerivAt_id (0 : ℝ)).mul_const S).const_add s).pow 2
  have h₂ := (((hasDerivAt_id (0 : ℝ)).mul_const X).const_add x).pow 2
  have hp : 0 < s^2+x^2 := by positivity
  let k := fun t : ℝ => (s+t*S)^2+(x+t*X)^2
  have hk : HasDerivAt k (2*s*S+2*x*X) 0 := by
    convert h₁.add h₂ using 1
    · rfl
    · simp
  have hroot : HasDerivAt Real.sqrt (1/(2*Real.sqrt (s^2+x^2))) (k 0) := by
    simpa [k] using Real.hasDerivAt_sqrt hp.ne'
  have hf := hroot.comp 0 hk
  convert hf using 1
  · rfl
  · unfold repeatedRadius
    field_simp [(Real.sqrt_pos.2 hp).ne']
    ring

theorem repeated_optimum_directional_eq_zero {u x s : ℝ} (hx : 0 < x) (hrs : x^2+s^2 < 1)
    (hmax : IsLocalMax (fun z : ℝ × ℝ => traceLog (repeatedSpectrumFamily u) (rho z.1 0 z.1 z.2))
      (x,s)) (X S : ℝ) :
    repeatedLDerivative (1/4) (1/2) u x s (repeatedRadius x s) X S
      ((x*X+s*S)/repeatedRadius x s) = 0 := by
  let ψ := fun t : ℝ => (x+t*X,s+t*S)
  have hψ : Continuous ψ := by dsimp [ψ]; fun_prop
  have hψ0 : ψ 0 = (x,s) := by simp [ψ]
  let F := fun z : ℝ × ℝ => traceLog (repeatedSpectrumFamily u) (rho z.1 0 z.1 z.2)
  have hm : IsLocalMax (F ∘ ψ) 0 := by
    have htt : Tendsto ψ (𝓝 0) (𝓝 (x,s)) := hψ0 ▸ hψ.continuousAt.tendsto
    show ∀ᶠ t in 𝓝 (0 : ℝ), F (ψ t) ≤ F (ψ 0)
    rw [hψ0]
    exact htt (show ∀ᶠ z in 𝓝 (x,s), F z ≤ F (x,s) from hmax)
  have hR := repeatedRadius_line_deriv (s := s) hx X S
  have hp := repeatedRadius_pos (s := s) hx
  have hr := repeatedRadius_lt_one hx hrs
  have hX : HasDerivAt (fun t : ℝ => x+t*X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const X).const_add x
  have hS : HasDerivAt (fun t : ℝ => s+t*S) S 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const S).const_add s
  have hF := repeatedScalarL_hasDerivAt (p := 1/4) (v := 1/2) (u := u)
    (by simpa using hx) (by simpa using hp) (by simpa using hr) hX hS hR
  have hF' := (hF.div_const (1+(1/4 : ℝ))).const_add (-Real.log 2)
  have ht : Tendsto ψ (𝓝 0) (𝓝 (x,s)) := hψ0 ▸ hψ.continuousAt.tendsto
  have hb := repeatedOptimizerParameterDomain_open.mem_nhds
    (show (x,s) ∈ repeatedOptimizerParameterDomain from ⟨hx,hrs⟩)
  have hEq : (F ∘ ψ) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => -Real.log 2 +
        repeatedScalarL (1/4) (1/2) u (x+t*X) (s+t*S)
          (repeatedRadius (x+t*X) (s+t*S))/(1+1/4)) := by
    filter_upwards [ht hb] with t hh
    have ht' : (0 < (ψ t).1) ∧ (ψ t).1^2+(ψ t).2^2 < 1 := hh
    have hh1 := repeatedRadius_pos (s := (ψ t).2) ht'.1
    have hh2 := repeatedRadius_lt_one ht'.1 ht'.2
    exact repeated_traceLog_explicit (p := 1/4) (v := 1/2) (u := u)
      (by norm_num) ht'.1 hh1 hh2 (repeatedRadius_sq (ψ t).1 (ψ t).2).symm
  have hFF := hF'.congr_of_eventuallyEq hEq
  have hzero := hm.hasDerivAt_eq_zero hFF
  simp only [zero_mul,add_zero] at hzero
  exact (div_eq_zero_iff.mp hzero).resolve_right (by norm_num)


/-- The actual optimal density matrix satisfies both stationary identities (4)
of the manuscript, without assuming the optimizer's analytical parametrization. -/
theorem repeated_optimum_is_stationary {u : ℝ} (hu : RepeatedParameter u)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (repeatedSpectrumFamily u)) pptPauliDomain q) :
    ∃ x s : ℝ, (x,s) ∈ repeatedOptimizerParameterDomain ∧
      affineState pauliBasis q = rho x 0 x s ∧
      repeatedStationary (1/4) (1/2) u x s (x^2+s^2) (repeatedLogH (repeatedRadius x s)) := by
  obtain ⟨x,s,hs,heq,hmax⟩ := repeated_optimum_isLocalMax_traceLog hu hq hmin
  refine ⟨x,s,hs,heq,?_⟩
  have hs' : 0 < x ∧ x^2+s^2 < 1 := hs
  obtain ⟨hx,hrs⟩ := hs'
  let r := repeatedRadius x s
  let p : ℝ := 1/4
  let v : ℝ := 1/2
  have hr : 0 < r := repeatedRadius_pos hx
  have hsq : r^2 = x^2+s^2 := (repeatedRadius_sq x s).trans (add_comm _ _)
  have hq' : 1-r^2 ≠ 0 := by linarith
  have hx' : 1+x ≠ 0 := by linarith
  have hrad := repeated_optimum_directional_eq_zero hx hrs hmax x s
  have htan := repeated_optimum_directional_eq_zero hx hrs hmax s (-x)
  change repeatedLDerivative p v u x s r x s ((x*x+s*s)/r) = 0 at hrad
  change repeatedLDerivative p v u x s r s (-x) ((x*s+s*(-x))/r) = 0 at htan
  have hradr : (x*x+s*s)/r = r := by rw [← pow_two,← pow_two,← hsq,pow_two,mul_div_cancel_right₀ _ hr.ne']
  have htanr : (x*s+s*(-x))/r = 0 := by rw [show x*s+s*(-x)=0 by ring,zero_div]
  rw [hradr] at hrad
  rw [htanr] at htan
  have hradform : repeatedLDerivative p v u x s r x s r =
      (v*x+u*s-r^2)/(1-r^2) - (x-p)/(1+x) := by
    unfold repeatedLDerivative
    field_simp [hr.ne',hx.ne',hx',hq']
    ring
  have htanform : repeatedLDerivative p v u x s r s (-x) 0 =
      (v*s-u*x)*repeatedLogH r - (s*(x-p))/(x*(1+x)) := by
    unfold repeatedLDerivative
    simp only [mul_zero,zero_div,neg_zero,zero_add,add_zero]
    field_simp [hx.ne',hx']
    ring
  rw [hradform,sub_eq_zero] at hrad
  rw [htanform,sub_eq_zero] at htan
  have h₁ := (div_eq_div_iff hq' hx').mp hrad
  have h₂ := (eq_div_iff (mul_ne_zero hx.ne' hx')).mp htan
  change repeatedStationary p v u x s (x^2+s^2) (repeatedLogH r)
  rw [← hsq]
  exact ⟨by linear_combination h₁, by linear_combination h₂⟩

end Vienna08
