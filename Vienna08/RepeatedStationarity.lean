module

public import Vienna08.Expressibility
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Tactic.LinearCombination
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

open Set Polynomial

namespace Vienna08
set_option maxHeartbeats 500000

/-- The two stationary equations with nonzero denominators cleared. -/
def repeatedStationary (p v u x s R H : ℝ) : Prop :=
  (1+x)*(v*x+u*s-R) = (1-R)*(x-p) ∧
  (v*s-u*x)*H*x*(1+x) = s*(x-p)

theorem repeatedStationary_conic {p v u x s R H : ℝ} (hR : R = x^2+s^2)
    (hs : repeatedStationary p v u x s R H) : stationaryConic p v u x s := by
  unfold stationaryConic
  rcases hs with ⟨h₁,-⟩
  rw [hR] at h₁
  linear_combination -h₁

theorem repeatedStationary_s_ne_zero {p v u x s R H : ℝ} (hu : 0 < u)
    (hx : 0 < x) (hH : H ≠ 0) (hs : repeatedStationary p v u x s R H) : s ≠ 0 := by
  intro he
  subst s
  have hn : (v*0-u*x)*H*x*(1+x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by nlinarith) hH) hx.ne') (by linarith)
  exact hn (by simpa only [zero_mul] using hs.2)

theorem repeatedStationary_eliminate_u {p v u x s R H : ℝ}
    (hR : R = x^2+s^2) (hs : repeatedStationary p v u x s R H) :
    H*x*(v*R*(1+x)-x*((1+p)*R+x-p)) = (R-x^2)*(x-p) := by
  obtain ⟨h₁,h₂⟩ := hs
  have hu : u*s*(1+x) = (1+p)*R+x-p-v*x*(1+x) := by linear_combination h₁
  calc
    _ = H*x*((v*s-u*x)*(1+x)*s) := by
      congr 1
      linear_combination v*(1+x)*hR + x*hu
    _ = s^2*(x-p) := by linear_combination s*h₂
    _ = _ := by rw [hR]; ring

noncomputable def radiusFiberPolynomial (p v R H : ℝ) : ℝ[X] :=
  C H*X*(C (v*R)*(1+X)-X*(C ((1+p)*R)+X-C p)) -
    (C R-X^2)*(X-C p)

theorem radiusFiberPolynomial_nonzero {p v R H : ℝ} (hp : p ≠ 0) (hR : R ≠ 0) :
    radiusFiberPolynomial p v R H ≠ 0 := by
  intro he
  have hz := congrArg (eval (0 : ℝ)) he
  have h : R*p = 0 := by simpa [radiusFiberPolynomial] using hz
  exact (mul_ne_zero hR hp) h

theorem eq_of_continuousOn_polynomial_fiber {S : Set ℝ} (hc : IsPreconnected S)
    {f : ℝ → ℝ} (hf : ContinuousOn f S) {P : ℝ[X]} (hP : P ≠ 0)
    (hroot : ∀ u ∈ S, P.eval (f u) = 0) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    f a = f b := by
  classical
  by_contra hn
  have hnon : (f '' S).Nontrivial := ⟨f a, ⟨a,ha,rfl⟩, f b, ⟨b,hb,rfl⟩, hn⟩
  have hinf := (hc.image f hf).infinite_of_nontrivial hnon
  have hsub : f '' S ⊆ ↑P.roots.toFinset := by
    rintro _ ⟨u,hu,rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP]
    exact hroot u hu
  exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)

/-- For the symmetric stationary family the squared radius cannot be constant
on any nontrivial connected parameter set. The hypotheses are only the
stationary equations; this does not assume or conclude non-Liouvillianity. -/
theorem repeatedStationary_radius_not_constant {S : Set ℝ} (hc : IsPreconnected S)
    (hn : S.Nontrivial) {p v R H : ℝ} (hp : p ≠ 0) (hR : R ≠ 0) (hH : H ≠ 0)
    {x s : ℝ → ℝ} (hx : ContinuousOn x S) (hs : ContinuousOn s S)
    (hu : ∀ u ∈ S, 0 < u) (hxpos : ∀ u ∈ S, 0 < x u)
    (hrad : ∀ u ∈ S, R = (x u)^2+(s u)^2)
    (hstat : ∀ u ∈ S, repeatedStationary p v u (x u) (s u) R H) : False := by
  obtain ⟨a,ha,b,hb,hab⟩ := hn
  have hx' : ∀ u ∈ S, x u = x a := by
    intro u hu'
    apply eq_of_continuousOn_polynomial_fiber hc hx
        (radiusFiberPolynomial_nonzero (v := v) (H := H) hp hR) _ hu' ha
    intro z hz
    have h := repeatedStationary_eliminate_u (hrad z hz) (hstat z hz)
    simpa [radiusFiberPolynomial, sub_eq_zero] using sub_eq_zero.mpr h
  have hs' : ∀ u ∈ S, s u = s a := by
    intro u hu'
    let P : ℝ[X] := X^2-C (R-(x a)^2)
    have hP : P ≠ 0 := by
      intro he
      have h := congrArg (fun P : ℝ[X] => P.coeff 2) he
      norm_num [P, pow_two, coeff_X_mul] at h
    apply eq_of_continuousOn_polynomial_fiber hc hs hP _ hu' ha
    intro z hz
    have h := hrad z hz
    rw [hx' z hz] at h
    simp [P]
    linarith
  have h₁ := (hstat a ha).1
  have h₂ := (hstat b hb).1
  rw [hx' b hb, hs' b hb] at h₂
  have hnon : s a ≠ 0 :=
    repeatedStationary_s_ne_zero (hu a ha) (hxpos a ha) hH (hstat a ha)
  have hmul : (a-b)*(s a*(1+x a)) = 0 := by linear_combination h₁-h₂
  exact mul_ne_zero (sub_ne_zero.mpr hab) (mul_ne_zero hnon (by linarith [hxpos a ha])) hmul

theorem repeatedStationary_direction_ne_zero {p v u x s R H : ℝ} (hpv : p ≠ v)
    (hR : R = x^2+s^2) (hpos : 0 < R) (hx : 0 < x) (hs0 : s ≠ 0)
    (hs : repeatedStationary p v u x s R H) : v*s-u*x ≠ 0 := by
  intro hn
  have hprod : s*(x-p) = 0 := by simpa [hn] using hs.2.symm
  have he : x = p := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hs0)
  have h₁ : (1+x)*(v*x+u*s-R) = 0 := by
    simpa [show x-p = 0 from sub_eq_zero.mpr he] using hs.1
  have h₂ := (mul_eq_zero.mp h₁).resolve_left (show 1+x ≠ 0 by linarith)
  have h₃ : (v-p)*R = 0 := by
    rw [←he]
    linear_combination s*hn + x*h₂ + v*hR
  exact (mul_ne_zero (sub_ne_zero.mpr hpv.symm) hpos.ne') h₃

/-- At the two points above x=0 the ratio of the logarithm arguments is not
constant. This algebraic claim survives passing to any extension of the
function field; the actual pole and curve arguments are separate. -/
theorem repeatedCurve_pole_ratio_transcendental
    {K F : Type*} [Field K] [Field F] [CharZero F] [Algebra K F]
    {p : K} (hp : p ≠ 0) {u s : F} (hu : Transcendental K u)
    (h : (1 + algebraMap K F p)*s^2 - u*s - algebraMap K F p = 0) :
    s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1 ∧ Transcendental K (((1+s)/(1-s))^2) := by
  let C := algebraicClosure K F
  have hs0 : s ≠ 0 := by
    intro he
    have h' : algebraMap K F p = 0 := by simpa [he] using h
    exact hp ((algebraMap K F).injective (h'.trans (map_zero _).symm))
  have hu1 : u ≠ 1 := by
    intro he
    apply hu
    rw [he]
    exact mem_algebraicClosure_iff.mp C.one_mem
  have hum : u ≠ -1 := by
    intro he
    apply hu
    rw [he]
    exact mem_algebraicClosure_iff.mp (C.neg_mem C.one_mem)
  have hs1 : s ≠ 1 := by
    intro he
    apply hu1
    rw [he] at h
    linear_combination -h
  have hsm : s ≠ -1 := by
    intro he
    apply hum
    rw [he] at h
    linear_combination h
  refine ⟨hs0,hs1,hsm,?_⟩
  apply Transcendental.pow _ (by decide : 0 < (2 : ℕ))
  intro ha
  let y := (1+s)/(1-s)
  have hy : y ∈ C := mem_algebraicClosure_iff.mpr ha
  have hden : 1-s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hyden : y+1 ≠ 0 := by
    intro he
    dsimp [y] at he
    field_simp [hden] at he
    have hn : (2 : F) ≠ 0 := by norm_num
    exact hn (by linear_combination he)
  have hsinv : s = (y-1)/(y+1) := by
    dsimp [y]
    field_simp [hden]
    ring
  have hs : s ∈ C := hsinv ▸ C.div_mem (C.sub_mem hy C.one_mem) (C.add_mem hy C.one_mem)
  have hp' : algebraMap K F p ∈ C := C.algebraMap_mem p
  have huf : u = ((1+algebraMap K F p)*s^2 - algebraMap K F p)/s := by
    apply (eq_div_iff hs0).2
    linear_combination -h
  have huz : u ∈ C := huf ▸ C.div_mem
    (C.sub_mem (C.mul_mem (C.add_mem C.one_mem hp') (by simpa [pow_two] using C.mul_mem hs hs)) hp') hs
  exact hu (mem_algebraicClosure_iff.mp huz)

end Vienna08
