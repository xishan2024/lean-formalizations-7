module
public import Vienna08.SimpleSpectralTrace
public import Vienna08.SimpleHyperbolicChart
public import Vienna08.RepeatedActualStationarity

@[expose] public section

open Set Filter
open scoped Topology

namespace Vienna08

set_option maxHeartbeats 1400000

noncomputable def simpleScalarL (p δ v u x η s r : ℝ) : ℝ :=
  (1/2)*Real.log (1-r^2)+(v*x+u*s)*repeatedLogH r+p*Real.log x+δ*η-
    (1+p)*Real.log (1+x*Real.cosh η)

theorem simple_traceLog_explicit {p δ v u x η s r : ℝ}
    (hp : -1<p) (hx : 0<x) (hr : 0<r) (hr1 : r<1) (hsq : s^2+x^2=r^2) :
    traceLog (rho p δ v u) (rho (x*Real.cosh η) (x*Real.sinh η) x s) =
      -Real.log 2+simpleScalarL p δ v u x η s r/(1+p) := by
  let R := x*Real.cosh η
  let w := x*Real.sinh η
  have hR : 0<R := mul_pos hx (Real.cosh_pos η)
  have hPlus : R+w=x*Real.exp η := by
    dsimp [R,w]; rw [← mul_add,Real.cosh_add_sinh]
  have hMinus : R-w=x*Real.exp (-η) := by
    dsimp [R,w]; rw [← mul_sub,Real.cosh_sub_sinh]
  have hw : |w|<R := by
    rw [abs_lt]
    constructor
    · have hh : 0<R+w := hPlus ▸ mul_pos hx (Real.exp_pos η)
      linarith
    · have hh : 0<R-w := hMinus ▸ mul_pos hx (Real.exp_pos (-η))
      linarith
  change traceLog (rho p δ v u) (rho R w x s) = _
  rw [unequal_traceLog_weighted hw hr hr1 hsq,Fin.sum_univ_four]
  have hd : 2*(1+R) ≠ 0 := by positivity
  have h1 : 1+r ≠ 0 := by positivity
  have h2 : 1-r ≠ 0 := by linarith
  have hlog : Real.log (1-r^2)=Real.log (1+r)+Real.log (1-r) := by
    rw [show 1-r^2=(1+r)*(1-r) by ring,Real.log_mul h1 h2]
  simp only [unequalChartEigenvalues,unequalChartWeights,Fin.isValue,ite_true,
    show (1 : Fin 4) ≠ 0 by decide,show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide,show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide,show (3 : Fin 4) ≠ 2 by decide,ite_false]
  rw [hPlus,hMinus,Real.log_div h1 hd,Real.log_div h2 hd,
    Real.log_div (mul_ne_zero hx.ne' (Real.exp_ne_zero _)) hd,
    Real.log_div (mul_ne_zero hx.ne' (Real.exp_ne_zero _)) hd,
    Real.log_mul hx.ne' (Real.exp_ne_zero _),Real.log_mul hx.ne' (Real.exp_ne_zero _),
    Real.log_exp,Real.log_exp,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : 1+R ≠ 0),
    simpleScalarL,hlog,repeatedLogH]
  change _ = -Real.log 2+((1/2)*(Real.log (1+r)+Real.log (1-r))+
    (v*x+u*s)*((Real.log (1+r)-Real.log (1-r))/(2*r))+p*Real.log x+δ*η-
    (1+p)*Real.log (1+R))/(1+p)
  field_simp [hr.ne',show 1+p≠0 by linarith]
  ring

noncomputable def simpleLDerivative (p δ v u x η s r X H S R : ℝ) : ℝ :=
  -(r*R)/(1-r^2) +
    (v*X+u*S)*repeatedLogH r +
    (v*x+u*s)*((1/(1-r^2)-repeatedLogH r)/r*R) +
    p*X/x+δ*H-
    (1+p)*(X*Real.cosh η+x*(Real.sinh η*H))/(1+x*Real.cosh η)

theorem simpleScalarL_hasDerivAt {p δ v u t X H S R : ℝ} {x η s r : ℝ → ℝ}
    (hx : 0<x t) (hr : 0<r t) (hr1 : r t<1)
    (hxD : HasDerivAt x X t) (hηD : HasDerivAt η H t)
    (hsD : HasDerivAt s S t) (hrD : HasDerivAt r R t) :
    HasDerivAt (fun k => simpleScalarL p δ v u (x k) (η k) (s k) (r k))
      (simpleLDerivative p δ v u (x t) (η t) (s t) (r t) X H S R) t := by
  have hq : 1-(r t)^2 ≠ 0 := by nlinarith [sq_nonneg (1-r t)]
  have h₁ := ((((hrD.pow 2).const_sub 1).log hq).const_mul (1/2 : ℝ))
  have h₂ := ((hxD.const_mul v).add (hsD.const_mul u)).mul
    ((repeatedLogH_hasDerivAt hr hr1).comp t hrD)
  have h₃ := (hxD.log hx.ne').const_mul p
  have h₄ := hηD.const_mul δ
  have hn : 1+x t*Real.cosh (η t) ≠ 0 := by positivity
  have h₅ := (((hxD.mul ((Real.hasDerivAt_cosh (η t)).comp t hηD)).const_add 1).log hn).const_mul (1+p)
  have h := (((h₁.add h₂).add h₃).add h₄).sub h₅
  convert h using 1
  · rfl
  · unfold simpleLDerivative
    simp only [Function.comp_apply,Pi.add_apply,Pi.pow_apply,Pi.mul_apply]
    ring

theorem simple_optimum_directional_eq_zero {u x η s : ℝ} (hx : 0<x)
    (hrs : x^2+s^2<1)
    (hmax : IsLocalMax (fun z : ℝ × ℝ × ℝ =>
      traceLog (simpleSpectrumFamily u) (simpleHyperbolicChart z)) (x,η,s))
    (X H S : ℝ) :
    simpleLDerivative (1/4) (1/8) (1/2) u x η s (repeatedRadius x s) X H S
      ((x*X+s*S)/repeatedRadius x s)=0 := by
  let ψ := fun t : ℝ => (x+t*X,η+t*H,s+t*S)
  have hψ : Continuous ψ := by dsimp [ψ]; fun_prop
  have hψ0 : ψ 0 = (x,η,s) := by simp [ψ]
  let F := fun z : ℝ × ℝ × ℝ => traceLog (simpleSpectrumFamily u) (simpleHyperbolicChart z)
  have ht : Tendsto ψ (𝓝 0) (𝓝 (x,η,s)) := hψ0 ▸ hψ.continuousAt.tendsto
  have hm : IsLocalMax (F ∘ ψ) 0 := by
    show ∀ᶠ t in 𝓝 (0 : ℝ), F (ψ t) ≤ F (ψ 0)
    rw [hψ0]
    exact ht (show ∀ᶠ z in 𝓝 (x,η,s), F z ≤ F (x,η,s) from hmax)
  have hR := repeatedRadius_line_deriv (s := s) hx X S
  have hp := repeatedRadius_pos (s := s) hx
  have hr := repeatedRadius_lt_one hx hrs
  have hX : HasDerivAt (fun t : ℝ => x+t*X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const X).const_add x
  have hH : HasDerivAt (fun t : ℝ => η+t*H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const H).const_add η
  have hS : HasDerivAt (fun t : ℝ => s+t*S) S 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const S).const_add s
  have hF := simpleScalarL_hasDerivAt (p := 1/4) (δ := 1/8) (v := 1/2) (u := u)
    (by simpa using hx) (by simpa using hp) (by simpa using hr) hX hH hS hR
  have hF' := (hF.div_const (1+(1/4 : ℝ))).const_add (-Real.log 2)
  have hb := simpleHyperbolicDomain_open.mem_nhds
    (show (x,η,s) ∈ simpleHyperbolicDomain from ⟨hx,hrs⟩)
  have hEq : (F ∘ ψ) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => -Real.log 2+
        simpleScalarL (1/4) (1/8) (1/2) u (x+t*X) (η+t*H) (s+t*S)
          (repeatedRadius (x+t*X) (s+t*S))/(1+1/4)) := by
    filter_upwards [ht hb] with t hh
    have ht' : 0 < (ψ t).1 ∧ (ψ t).1^2+(ψ t).2.2^2<1 := hh
    have hh1 := repeatedRadius_pos (s := (ψ t).2.2) ht'.1
    have hh2 := repeatedRadius_lt_one ht'.1 ht'.2
    exact simple_traceLog_explicit (p := 1/4) (δ := 1/8) (v := 1/2) (u := u)
      (η := η+t*H) (by norm_num) ht'.1 hh1 hh2
      (repeatedRadius_sq (ψ t).1 (ψ t).2.2).symm
  have hFF := hF'.congr_of_eventuallyEq hEq
  have hzero := hm.hasDerivAt_eq_zero hFF
  simp only [zero_mul,add_zero] at hzero
  exact (div_eq_zero_iff.mp hzero).resolve_right (by norm_num)

theorem simpleStationary_three_equations {p δ v u x η s r : ℝ}
    (hx : 0<x) (hr : 0<r) (hr1 : r<1) (hsq : r^2=x^2+s^2)
    (hD : ∀ X H S,
      simpleLDerivative p δ v u x η s r X H S ((x*X+s*S)/r)=0) :
    let R := x*Real.cosh η
    let h := repeatedLogH r
    δ = (1+p)*x*Real.sinh η/(1+R) ∧
      (v*x+u*s-r^2)/(1-r^2)=(R-p)/(1+R) ∧
      (v*s-u*x)*h=s*(R-p)/(x*(1+R)) := by
  let R := x*Real.cosh η
  let h := repeatedLogH r
  let Q := (v*x+u*s)*(1/(1-r^2)-h)/r^2-1/(1-r^2)
  have hRn : 1+R ≠ 0 := by dsimp [R]; positivity
  have hrr : 1-r^2 ≠ 0 := by nlinarith
  have hH := hD 0 1 0
  have hX := hD 1 0 0
  have hS := hD 0 0 1
  have heqX : x*Q+v*h+p/x-(1+p)*Real.cosh η/(1+R)=0 := by
    unfold simpleLDerivative at hX
    dsimp only [Q,h,R]
    field_simp [hx.ne',hr.ne',hrr,hRn] at hX ⊢
    linear_combination hX
  have heqS : s*Q+u*h=0 := by
    unfold simpleLDerivative at hS
    simp only [mul_zero,zero_mul,zero_add,add_zero,div_zero,zero_div,mul_one,sub_zero] at hS
    dsimp only [Q,h,R]
    field_simp [hx.ne',hr.ne',hrr,hRn] at hS ⊢
    linear_combination hS
  refine ⟨?_,?_,?_⟩
  · unfold simpleLDerivative at hH
    simp only [mul_zero,zero_mul,div_zero,zero_div,add_zero,zero_add,mul_one,sub_zero] at hH
    linear_combination hH
  · have hl : r^2*Q+(v*x+u*s)*h = (v*x+u*s-r^2)/(1-r^2) := by
      dsimp only [Q]
      field_simp [hr.ne',hrr]
      ring
    have hh : r^2*Q+(v*x+u*s)*h+p-(1+p)*R/(1+R)=0 := by
      have hden : x*(p/x)=p := by rw [mul_comm]; exact div_mul_cancel₀ _ hx.ne'
      have hden' : x*((1+p)*Real.cosh η/(1+R))=(1+p)*R/(1+R) := by
        dsimp [R]; ring
      have hn := congrArg (fun q => x*q) heqX
      rw [mul_sub,mul_add,mul_add,hden,hden'] at hn
      linear_combination hn+s*heqS+Q*hsq
    rw [hl] at hh
    field_simp [hrr,hRn] at hh ⊢
    linear_combination hh
  · change (v*s-u*x)*h=s*(R-p)/(x*(1+R))
    field_simp [hx.ne',hRn] at heqX ⊢
    dsimp [R] at *
    linear_combination s*heqX-x^2*(1+x*Real.cosh η)*heqS

end Vienna08
