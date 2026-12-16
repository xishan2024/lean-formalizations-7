module
public import Vienna08.SimpleSlopeRational

@[expose] public section

open Polynomial Set

namespace Vienna08

set_option maxHeartbeats 1400000

noncomputable def simpleRadiusPhi : ℝ[X] :=
  X^2-C ((1/10 : ℝ)^2)*(1+X)^2

noncomputable def simpleRadiusQ (r2 h : ℝ) : ℝ[X] :=
  C h*simpleRadiusPhi*(C ((5/4)*r2)+X-C (1/4))+(C r2-simpleRadiusPhi)*(X-C (1/4))

noncomputable def simpleRadiusFiber (r2 h : ℝ) : ℝ[X] :=
  C (h^2)*simpleRadiusPhi*(C (r2/2)*(1+X))^2-(simpleRadiusQ r2 h)^2

theorem simpleRadiusFiber_nonzero {r2 h : ℝ} (hr : r2 ≠ 0) :
    simpleRadiusFiber r2 h ≠ 0 := by
  intro hP
  have h := congrArg (Polynomial.eval (1/9 : ℝ)) hP
  have hphi : simpleRadiusPhi.eval (1/9) = 0 := by
    norm_num [simpleRadiusPhi]
  simp only [simpleRadiusFiber, simpleRadiusQ,eval_sub,eval_mul,eval_add,eval_pow,eval_one,eval_C,
    eval_X,eval_zero,hphi,mul_zero,zero_mul,zero_add,sub_zero,zero_sub] at h
  have h0 := neg_eq_zero.mp h
  exact (pow_ne_zero 2 (mul_ne_zero hr (by norm_num))) h0

theorem simpleRadius_equation_of_stationary {u x s R r2 h : ℝ}
    (hR : 1+R ≠ 0) (hx : x≠0) (hrr : 1-r2 ≠ 0)
    (hr2 : r2=x^2+s^2) (hphi : x^2=simpleRadiusPhi.eval R)
    (hm : ((1/2)*x+u*s-r2)/(1-r2)=(R-1/4)/(1+R))
    (hc : ((1/2)*s-u*x)*h=s*(R-1/4)/(x*(1+R))) :
    (simpleRadiusFiber r2 h).eval R=0 := by
  have hhM : ((1/2)*x+u*s)*(1+R)=(5/4)*r2+R-1/4 := by
    field_simp [hR,hrr] at hm
    linear_combination (1/8 : ℝ)*hm
  have hhC : ((1/2)*s-u*x)*h*x*(1+R)=s*(R-1/4) := by
    field_simp [hx,hR] at hc
    linear_combination (1/8 : ℝ)*hc
  have hQ : h*x*((r2/2)*(1+R)) =
      h*x^2*((5/4)*r2+R-1/4)+(r2-x^2)*(R-1/4) := by
    linear_combination s*hhC+h*x^2*hhM+
      (h*x*(1+R)/2-(R-1/4))*hr2
  have hprod := congrArg (fun z : ℝ => z^2) hQ
  simp only [simpleRadiusFiber,simpleRadiusQ,eval_sub,eval_mul,eval_add,eval_pow,eval_one,eval_C,
    eval_X]
  rw [← hphi]
  linear_combination hprod

/-- A continuous stationary branch on a nontrivial connected set of
input parameters cannot have constant radius. -/
theorem simple_stationary_radius_not_constant {S : Set ℝ} (hcon : IsPreconnected S)
    (hn : S.Nontrivial) {x s R : ℝ → ℝ} {r2 h : ℝ}
    (hr : r2 ≠ 0) (hrr : 1-r2 ≠ 0)
    (hX : ContinuousOn x S) (hS : ContinuousOn s S) (hRc : ContinuousOn R S)
    (hx : ∀ u ∈ S, 0<x u) (hs : ∀ u ∈ S,s u≠0) (hR : ∀ u∈S,1+R u≠0)
    (hr2 : ∀ u∈S, r2=(x u)^2+(s u)^2) (hphi : ∀ u∈S,(x u)^2=simpleRadiusPhi.eval (R u))
    (hm : ∀ u∈S, ((1/2)*x u+u*s u-r2)/(1-r2)=(R u-1/4)/(1+R u))
    (hc : ∀ u∈S, ((1/2)*s u-u*x u)*h=s u*(R u-1/4)/(x u*(1+R u))) : False := by
  obtain ⟨a,ha,b,hb,hab⟩ := hn
  have hRf : ∀ t∈S,R t=R a := by
    intro t ht
    refine eq_of_continuousOn_polynomial_fiber hcon hRc (simpleRadiusFiber_nonzero (h := h) hr) ?_ ht ha
    intro t ht
    exact simpleRadius_equation_of_stationary (hR t ht) (hx t ht).ne' hrr (hr2 t ht)
      (hphi t ht) (hm t ht) (hc t ht)
  have hXf : ∀ t∈S,x t=x a := by
    intro t ht
    have hh := hphi t ht
    rw [hRf t ht,← hphi a ha] at hh
    exact (mul_self_inj_of_nonneg (hx t ht).le (hx a ha).le).mp (by simpa only [pow_two] using hh)
  have hSf : ∀ t∈S,s t=s a := by
    intro t ht
    let P : ℝ[X] := X^2-C (r2-(x a)^2)
    have hP : P ≠ 0 := by
      intro he
      have hh := congrArg (fun p : ℝ[X] => p.coeff 2) he
      norm_num [P,pow_two,coeff_X_mul] at hh
    refine eq_of_continuousOn_polynomial_fiber hcon hS hP ?_ ht ha
    intro q hq
    have hh := hr2 q hq
    rw [hXf q hq] at hh
    simp [P]
    linarith
  have he₁ := hm a ha
  have he₂ := hm b hb
  rw [hXf b hb,hSf b hb,hRf b hb] at he₂
  have he : ((1/2)*x a+a*s a-r2)/(1-r2)=((1/2)*x a+b*s a-r2)/(1-r2) :=
    he₁.trans he₂.symm
  have hh := (div_left_inj' hrr).mp he
  have hz : (a-b)*s a=0 := by linear_combination hh
  exact mul_ne_zero (sub_ne_zero.mpr hab) (hs a ha) hz

end Vienna08
