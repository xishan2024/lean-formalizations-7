module
public import Vienna08.SimpleFirstCover

@[expose] public section

open Polynomial

namespace Vienna08

theorem algebraic_eval₂_of_algebraic
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {t : F} (ht : IsAlgebraic K t) (S : K[X]) :
    IsAlgebraic K (S.eval₂ (algebraMap K F) t) := by
  induction S using Polynomial.induction_on' with
  | add a b ha hb => rw [eval₂_add]; exact ha.add hb
  | monomial n a =>
    rw [eval₂_monomial]
    exact (isAlgebraic_algebraMap a).mul (ht.pow n)

theorem transcendental_of_rationalLevel
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (P Q : K[X]) {c t : F} (hc : Transcendental K c)
    (hQ : Q.eval₂ (algebraMap K F) t ≠ 0)
    (h : P.eval₂ (algebraMap K F) t = c * Q.eval₂ (algebraMap K F) t) :
    Transcendental K t := by
  intro ht
  apply hc
  rw [(eq_div_iff hQ).mpr h.symm, div_eq_mul_inv]
  exact (algebraic_eval₂_of_algebraic ht P).mul (algebraic_eval₂_of_algebraic ht Q).inv

/-- A transcendental level of a nonconstant rational function has no critical
points, provided its numerator and denominator have no common zero there. -/
theorem rationalLevel_derivative_ne_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (P Q : K[X]) {c t : F} (hc : Transcendental K c)
    (hQ : Q.eval₂ (algebraMap K F) t ≠ 0)
    (h : P.eval₂ (algebraMap K F) t = c * Q.eval₂ (algebraMap K F) t)
    (hW : P.derivative * Q - P * Q.derivative ≠ 0) :
    P.derivative.eval₂ (algebraMap K F) t -
      c * Q.derivative.eval₂ (algebraMap K F) t ≠ 0 := by
  intro he
  have ht : IsAlgebraic K t := by
    refine ⟨P.derivative * Q - P * Q.derivative, hW, ?_⟩
    change (P.derivative * Q - P * Q.derivative).eval₂ (algebraMap K F) t = 0
    rw [eval₂_sub, eval₂_mul, eval₂_mul, h, sub_eq_zero.mp he]
    ring
  exact transcendental_of_rationalLevel P Q hc hQ h ht

section ExplicitLevel

variable (K : Type*) [Field K] [CharZero K]

noncomputable def simpleLevelNum : K[X] :=
  C (-5/4) * X^4 + C 3 * X^3 + C (-41/40) * X^2 +
    C (3/100) * X + C (-1/8000)

noncomputable def simpleLevelDen : K[X] := C 2 * X^3 - C (1/50) * X

theorem simpleLevel_Wronskian_ne :
    (simpleLevelNum K).derivative * simpleLevelDen K -
    simpleLevelNum K * (simpleLevelDen K).derivative ≠ 0 := by
  intro h
  have hc := congrArg (fun p : K[X] => p.coeff 6) h
  simp only [coeff_sub, coeff_zero, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  norm_num [Finset.sum_range_succ, coeff_derivative, simpleLevelNum,
    simpleLevelDen, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc

variable {F : Type*} [Field F] [CharZero F] [Algebra K F]

theorem simpleLevel_evals (t : F) :
    (simpleLevelNum K).eval₂ (algebraMap K F) t =
      (-5/4)*t^4+3*t^3-(41/40)*t^2+(3/100)*t-1/8000 ∧
    (simpleLevelDen K).eval₂ (algebraMap K F) t = 2*t^3-(1/50)*t := by
  constructor <;>
    simp only [simpleLevelNum, simpleLevelDen, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
      eval₂_C, eval₂_ofNat, eval₂_X, map_div₀, map_neg, map_ofNat, map_one] <;> ring

theorem simpleLevel_root_exists [IsAlgClosed F] (c : F) :
    ∃ t : F, (simpleLevelNum K).eval₂ (algebraMap K F) t =
          c * (simpleLevelDen K).eval₂ (algebraMap K F) t ∧
      (simpleLevelDen K).eval₂ (algebraMap K F) t ≠ 0 := by
  let P := (simpleLevelNum K).map (algebraMap K F) - C c * (simpleLevelDen K).map (algebraMap K F)
  have hP4 : P.coeff 4 = -5/4 := by
    norm_num [P, simpleLevelNum, simpleLevelDen, coeff_sub, coeff_add, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_C, coeff_map, map_ofNat]
  have hd : P.degree ≠ 0 := by
    have hle : (4 : WithBot ℕ) ≤ P.degree := le_degree_of_ne_zero (by rw [hP4]; norm_num)
    intro hz
    rw [hz] at hle
    exact (by decide : ¬ ((4 : WithBot ℕ) ≤ 0)) hle
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P hd
  have he : (simpleLevelNum K).eval₂ (algebraMap K F) t =
      c * (simpleLevelDen K).eval₂ (algebraMap K F) t := by
    apply sub_eq_zero.mp
    simpa only [P, IsRoot, eval_sub, eval_mul, eval_C, eval_map] using ht
  refine ⟨t,he,?_⟩
  obtain ⟨hnum,hden⟩ := simpleLevel_evals K t
  intro hzero
  have hz : 2*t*(t-1/10)*(t+1/10)=0 := by
    rw [hden] at hzero
    linear_combination hzero
  rw [hzero,mul_zero,hnum] at he
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · rw [h] at he
        norm_num at he
    · rw [sub_eq_zero.mp h] at he
      norm_num at he
  · have ht' : t = -1/10 := by linear_combination h
    rw [ht'] at he
    norm_num at he

theorem simpleLevel_simple_root [IsAlgClosed F] {c : F} (hc : Transcendental K c) :
    ∃ t : F, (simpleLevelNum K).eval₂ (algebraMap K F) t =
          c * (simpleLevelDen K).eval₂ (algebraMap K F) t ∧
      (simpleLevelDen K).eval₂ (algebraMap K F) t ≠ 0 ∧
      (simpleLevelNum K).derivative.eval₂ (algebraMap K F) t -
          c * (simpleLevelDen K).derivative.eval₂ (algebraMap K F) t ≠ 0 := by
  obtain ⟨t,h,hden⟩ := simpleLevel_root_exists K c
  exact ⟨t,h,hden,rationalLevel_derivative_ne_zero _ _ hc hden h (simpleLevel_Wronskian_ne K)⟩

theorem simpleLevel_cross_multiply {t : F} (ht : t ≠ 0) :
    (simpleLevelNum K).eval₂ (algebraMap K F) t =
      4*t^2 * (((5/4)*simpleHypZ t-1/4)*(1-simpleHypZ t)) ∧
    (simpleLevelDen K).eval₂ (algebraMap K F) t = 4*t^2*simpleHypW t := by
  obtain ⟨hn,hd⟩ := simpleLevel_evals K t
  rw [hn,hd]
  unfold simpleHypZ simpleHypW
  constructor <;> field_simp <;> ring

theorem simpleHyp_zsq_sub_wsq {t : F} (ht : t ≠ 0) :
    simpleHypZ t^2-simpleHypW t^2=(1/10 : F)^2 := by
  unfold simpleHypZ simpleHypW
  field_simp
  ring

/-- A transverse root on the affine hyperbola occurs on each imaginary
line b = I*w at a transcendental parameter. -/
theorem simpleLevel_intersection [IsAlgClosed F] {I u : F} (hI : I^2=-1)
    (hc : Transcendental K ((1/2 : F) + I*u)) :
    ∃ t : F, t ≠ 0 ∧ simpleHypW t ≠ 0 ∧ simpleHypZ t ≠ 1 ∧
      Transcendental K t ∧
      (5/2)*(I*simpleHypW t)-u ≠ 0 ∧
      (5/4)*(I*simpleHypW t)^2-u*(I*simpleHypW t)+simpleHypConstant t=0 ∧
      (simpleLevelNum K).derivative.eval₂ (algebraMap K F) t -
          (1/2 + I*u) * (simpleLevelDen K).derivative.eval₂ (algebraMap K F) t ≠ 0 := by
  obtain ⟨t,h,hd,hderiv⟩ := simpleLevel_simple_root K hc
  have ht : t ≠ 0 := by
    intro he
    apply hd
    rw [(simpleLevel_evals K t).2, he]
    ring
  obtain ⟨hn,hd'⟩ := simpleLevel_cross_multiply K ht
  have hw : simpleHypW t ≠ 0 := by
    intro hzero
    rw [hd',hzero,mul_zero] at hd
    exact hd rfl
  have hh : (5/4*simpleHypZ t-1/4)*(1-simpleHypZ t) = (1/2+I*u)*simpleHypW t := by
    rw [hn,hd'] at h
    apply mul_left_cancel₀ (mul_ne_zero (show (4:F) ≠ 0 by norm_num) (pow_ne_zero 2 ht))
    linear_combination h
  have hz : simpleHypZ t ≠ 1 := by
    intro he
    rw [he,sub_self,mul_zero] at hh
    rcases mul_eq_zero.mp hh.symm with hp | hp
    · exact hc (hp.symm ▸ isAlgebraic_zero)
    · exact hw hp
  have htr := transcendental_of_rationalLevel _ _ hc hd h
  have hb : (5/2)*(I*simpleHypW t)-u ≠ 0 := by
    intro he
    have hu : u = (5/2)*(I*simpleHypW t) := (sub_eq_zero.mp he).symm
    have hc' : (1/2 : F)+I*u = 1/2-(5/2)*simpleHypW t := by
      rw [hu]
      linear_combination (5/2 : F)*simpleHypW t * hI
    let P := simpleLevelNum K - C (1/2) * simpleLevelDen K +
      C (5/2) * (X^2-C ((1/10)^2))^2
    have hP4 : P.coeff 4 = 5/4 := by
      have heq : (X^2-C ((1/10:K)^2))^2 =
          X^4 - C (2*(1/10)^2) * X^2 + C ((1/10)^4) := by
        simp only [map_mul,map_pow, C_ofNat]; ring
      simp only [P,heq]
      norm_num [simpleLevelNum,simpleLevelDen,coeff_add,coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C]
    have hp : P ≠ 0 := by
      intro hP
      rw [hP, coeff_zero] at hP4
      norm_num at hP4
    apply htr
    refine ⟨P,hp,?_⟩
    change P.eval₂ (algebraMap K F) t = 0
    simp only [P,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,map_div₀,map_ofNat,map_one,map_pow]
    rw [h,hc',hd']
    unfold simpleHypW
    field_simp
    ring
  refine ⟨t,ht,hw,hz,htr,hb,?_,hderiv⟩
  unfold simpleHypConstant
  rw [mul_pow,hI]
  linear_combination hh + (5/4 : F)*simpleHyp_zsq_sub_wsq ht

end ExplicitLevel

end Vienna08
