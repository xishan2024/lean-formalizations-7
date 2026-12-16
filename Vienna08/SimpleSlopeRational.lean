module
public import Vienna08.SimpleActualEnvelope

@[expose] public section

open Set

namespace Vienna08

set_option maxHeartbeats 1200000

theorem simple_stationary_denominators {u x η s r : ℝ}
    (hu : SimpleParameter u) (hx : 0<x) (hr : 0<r) (hr1 : r<1)
    (hr2 : r^2=x^2+s^2)
    (hδ : (1/8 : ℝ)=(1+1/4)*x*Real.sinh η/(1+x*Real.cosh η))
    (hm : ((1/2)*x+u*s-r^2)/(1-r^2)=(x*Real.cosh η-1/4)/(1+x*Real.cosh η))
    (hc : ((1/2)*s-u*x)*repeatedLogH r=s*(x*Real.cosh η-1/4)/(x*(1+x*Real.cosh η))) :
    s ≠ 0 ∧ (1/2)*s-u*x ≠ 0 := by
  have hL : 0 < repeatedLogH r := repeatedLogH_pos hr hr1
  have hR : 0 < x*Real.cosh η := mul_pos hx (Real.cosh_pos η)
  have hRn : 1+x*Real.cosh η ≠ 0 := by positivity
  have hS : s ≠ 0 := by
    intro h
    rw [h] at hc
    simp only [mul_zero,zero_mul,zero_sub,zero_div,neg_mul] at hc
    nlinarith [mul_pos (mul_pos hu.1 hx) hL]
  refine ⟨hS,?_⟩
  intro hz
  have hR' : x*Real.cosh η = 1/4 := by
    rw [hz,zero_mul,eq_comm,div_eq_zero_iff] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hc.resolve_right (mul_ne_zero hx.ne' hRn))).resolve_left hS)
  have hW : x*Real.sinh η = 1/8 := by
    have hh := (eq_div_iff hRn).mp hδ
    rw [hR'] at hh
    linear_combination -(4/5 : ℝ)*hh
  have hcs := congrArg (fun y : ℝ => x^2*y) (Real.cosh_sq_sub_sinh_sq η)
  have hX : x^2 = (1/4)^2-(1/8)^2 := by
    calc
      _ = (x*Real.cosh η)^2-(x*Real.sinh η)^2 := by
        linear_combination -hcs
      _ = _ := by rw [hR',hW]
  have hm' : (1/2)*x+u*s=r^2 := by
    rw [hR',sub_self,zero_div] at hm
    have hrr : 1-r^2 ≠ 0 := by nlinarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hm).resolve_right hrr)
  have hrr' : x*r^2 = (1/2)*r^2 := by
    linear_combination -x*hm'-s*hz-(1/2 : ℝ)*hr2
  have hxv : x=1/2 := by
    exact (mul_right_cancel₀ (pow_ne_zero _ hr.ne') hrr')
  rw [hxv] at hX
  norm_num at hX

theorem simpleOptimalTraceLog_rational_deriv {u : ℝ} (hu : SimpleParameter u) :
    ∃ x η s r : ℝ,
      (x,η,s) ∈ simpleHyperbolicDomain ∧
      affineState pauliBasis (simpleOptimizer u) = simpleHyperbolicChart (x,η,s) ∧
      0<r ∧ r<1 ∧ r^2=x^2+s^2 ∧ s ≠ 0 ∧ (1/2)*s-u*x ≠ 0 ∧
      let R := x*Real.cosh η
      HasDerivAt simpleOptimalTraceLog
        ((s^2*(R-1/4)/(x*(1+R)*((1/2)*s-u*x)))/(1+1/4)) u := by
  obtain ⟨hq,hmin⟩ := simpleOptimizer_spec hu
  obtain ⟨x,η,s,r,hz,hc,hr,hr1,hr2,hδ,hm,hS,hCurve⟩ := simple_optimum_actual_curve hu hq hmin
  obtain ⟨hS0,hD⟩ := simple_stationary_denominators hu hz.1 hr hr1 hr2 hδ hm hS
  have hRad : repeatedRadius x s = r := by
    have hs := repeatedRadius_sq x s
    have hp := repeatedRadius_pos (s := s) hz.1
    nlinarith [mul_pos (show 0 < repeatedRadius x s+r by positivity)
      (show 0 < repeatedRadius x s+r by positivity)]
  have hsl := simpleOptimalTraceLog_chart_slope hu hz hc
  rw [hRad] at hsl
  refine ⟨x,η,s,r,hz,hc,hr,hr1,hr2,hS0,hD,?_⟩
  convert hsl using 1
  have hD' : (1/2 : ℝ)*s-u*x ≠ 0 := hD
  have hquot : (s*(x*Real.cosh η-1/4)/(x*(1+x*Real.cosh η))) /
      ((1/2)*s-u*x) = repeatedLogH r :=
    (div_eq_iff hD').mpr (hS.symm.trans (mul_comm _ _))
  rw [div_div] at hquot
  rw [pow_two,mul_assoc,mul_div_assoc,hquot]

theorem simple_log_relation_of_stationary {u x η s r : ℝ}
    (hx : 0<x) (hr : 0<r) (hr1 : r<1) (hs : s ≠ 0) (hvs : (1/2)*s-u*x ≠ 0)
    (hc : ((1/2)*s-u*x)*repeatedLogH r=s*(x*Real.cosh η-1/4)/(x*(1+x*Real.cosh η))) :
    2*r*(s^2*(x*Real.cosh η-1/4)/(x*(1+x*Real.cosh η)*((1/2)*s-u*x)))/s =
      Real.log (repeatedLogY r) := by
  have hquot : (s*(x*Real.cosh η-1/4)/(x*(1+x*Real.cosh η))) /
      ((1/2)*s-u*x) = repeatedLogH r :=
    (div_eq_iff hvs).mpr (hc.symm.trans (mul_comm _ _))
  rw [div_div] at hquot
  have hB : s^2*(x*Real.cosh η-1/4)/(x*(1+x*Real.cosh η)*((1/2)*s-u*x)) =
      s*repeatedLogH r := by rw [pow_two,mul_assoc,mul_div_assoc,hquot]
  have hR : 1+r ≠ 0 := by positivity
  have hR' : 1-r ≠ 0 := by linarith
  rw [hB,repeatedLogY,Real.log_div hR hR']
  unfold repeatedLogH
  field_simp [hr.ne',hs]

end Vienna08
