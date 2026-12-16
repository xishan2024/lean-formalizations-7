module
public import Vienna08.TranscendentalLogObstruction
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

open HahnSeries Polynomial
open scoped LaurentSeries RatFunc

namespace Vienna08

variable {F : Type*} [Field F] [CharZero F]

theorem laurent_algebraMap_C (c : F) :
    algebraMap F F⸨X⸩ c = HahnSeries.C c := by
  first
  | rfl
  | rw [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,Algebra.algebraMap_self_apply,
      HahnSeries.ofPowerSeries_C]

theorem laurent_single_one_transcendental :
    Transcendental F (single 1 1 : F⸨X⸩) := by
  rw [transcendental_iff_injective]
  have he : (aeval (single 1 1 : F⸨X⸩)).toRingHom = algebraMap F[X] F⸨X⸩ := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,laurent_algebraMap_C,
        Polynomial.algebraMap_hahnSeries_apply,Polynomial.coe_C,HahnSeries.ofPowerSeries_C]
    · change (aeval (single 1 1 : F⸨X⸩)) Polynomial.X = _
      rw [aeval_X,Polynomial.algebraMap_hahnSeries_apply,Polynomial.coe_X]
      exact PowerSeries.coe_X.symm
  change Function.Injective (aeval (single 1 1 : F⸨X⸩)).toRingHom
  rw [he]
  exact FaithfulSMul.algebraMap_injective F[X] F⸨X⸩

theorem laurent_X_sub_one_transcendental :
    Transcendental F (single 1 1 - 1 : F⸨X⸩) := by
  intro h
  exact laurent_single_one_transcendental (show IsAlgebraic F (single 1 1 : F⸨X⸩) by
    simpa using h.add (isAlgebraic_one : IsAlgebraic F (1 : F⸨X⸩)))

theorem repeatedConic_discrim_shift_identity {K : Type*} [Field K] [CharZero K]
    (U T : K) :
    discrim (5/4) (-U*(1+(T-1))) ((3/4)*(T-1)^2+(1/2)*(T-1)-1/4) =
      T*(5+(U^2-15/4)*T) := by
  unfold discrim
  ring

/-- At x = -1 the discriminant in s has a simple zero; its other
factor there is the nonzero constant 5, for every input coefficient. -/
theorem repeatedConic_discrim_not_square_laurent (u : F) (S : F⸨X⸩) :
    let x : F⸨X⸩ := single 1 1 - 1
    let U := algebraMap F F⸨X⸩ u
    discrim (5/4) (-U*(1+x)) ((3/4)*x^2+(1/2)*x-1/4) ≠ S^2 := by
  let T : F⸨X⸩ := single 1 1
  let U := algebraMap F F⸨X⸩ u
  let A : F := u^2-15/4
  let Q : F⸨X⸩ := HahnSeries.C 5 + single 1 A
  have ht : T ≠ 0 := single_ne_zero one_ne_zero
  have ht' : T.order = 1 := order_single one_ne_zero
  have hq₀ : Q.coeff 0 = 5 := by
    simp [Q,HahnSeries.C_apply,coeff_single]
  have hq : Q ≠ 0 := ne_zero_of_coeff_ne_zero (hq₀ ▸ (by norm_num : (5 : F) ≠ 0))
  have hq' : Q.order = 0 := by
    apply le_antisymm (order_le_of_coeff_ne_zero (show Q.coeff 0 ≠ 0 by rw [hq₀]; norm_num))
    by_contra! h
    have hz : Q.coeff Q.order = 0 := by
      simp only [Q,coeff_add',Pi.add_apply,HahnSeries.C_apply,coeff_single]
      have h0 : Q.order ≠ 0 := h.ne
      have h1 : Q.order ≠ 1 := by omega
      have hh0 : (single 0 5 + single 1 A : F⸨X⸩).order ≠ 0 := h0
      have hh1 : (single 0 5 + single 1 A : F⸨X⸩).order ≠ 1 := h1
      simp only [if_neg hh0,if_neg hh1,add_zero]
    exact hq (coeff_order_eq_zero.mp hz)
  have hd : discrim (5/4) (-U*(1+(T-1))) ((3/4)*(T-1)^2+(1/2)*(T-1)-1/4) = T*Q := by
    have c5 : (C 5 : F⸨X⸩) = 5 := by rw [← laurent_algebraMap_C]; exact map_ofNat _ _
    have cA : (single 1 A : F⸨X⸩) = (U^2-15/4)*T := by
      rw [show U^2-15/4 = algebraMap F F⸨X⸩ A by
        dsimp [A,U]; simp only [map_sub,map_pow,map_div₀,map_ofNat]]
      rw [laurent_algebraMap_C]
      change single 1 A = HahnSeries.C A * single 1 1
      rw [HahnSeries.C_apply,single_mul_single,mul_one,zero_add]
    dsimp only [Q]
    rw [c5,cA]
    letI : CharZero F⸨X⸩ := charZero_of_injective_algebraMap (algebraMap F F⸨X⸩).injective
    exact repeatedConic_discrim_shift_identity U T
  change discrim (5/4) (-U*(1+(T-1))) ((3/4)*(T-1)^2+(1/2)*(T-1)-1/4) ≠ S^2
  rw [hd]
  intro he
  have hs : S ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by decide : 2 ≠ 0)] at he
    exact mul_ne_zero ht hq he
  have he' := congrArg HahnSeries.order he
  rw [order_mul ht hq,ht',hq',pow_two,order_mul hs hs] at he'
  omega

/-- The conic in s has no rational root, even after replacing the
constant field by any characteristic-zero extension. -/
theorem repeatedConic_no_rational_root (u : F) (s : RatFunc F) :
    let x : RatFunc F := RatFunc.X
    let U := algebraMap F (RatFunc F) u
    (5/4)*s^2-U*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 ≠ 0 := by
  let x : RatFunc F := RatFunc.X
  let U := algebraMap F (RatFunc F) u
  let e := evalTranscendentalRatFunc (single 1 1 - 1 : F⸨X⸩) laurent_X_sub_one_transcendental
  have hx : e x = single 1 1 - 1 := evalTranscendentalRatFunc_X _ _
  have hu : e U = algebraMap F F⸨X⸩ u := e.commutes u
  change (5/4 : RatFunc F)*s^2-U*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 ≠ 0
  intro he
  have hp : (5/4 : RatFunc F)*(s*s)+(-U*(1+x))*s+
      ((3/4)*x^2+(1/2)*x-1/4)=0 := by
    change (5/4 : RatFunc F)*s^2-U*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 = 0 at he
    linear_combination he
  have hd := congrArg e (discrim_eq_sq_of_quadratic_eq_zero hp)
  apply repeatedConic_discrim_not_square_laurent u (e (2*(5/4)*s + -U*(1+x)))
  simpa only [discrim,map_sub,map_add,map_neg,map_mul,map_div₀,map_ofNat,map_one,map_pow,hx,hu] using hd

noncomputable def repeatedConicPolynomial (u : F) : (RatFunc F)[X] :=
  let x : RatFunc F := RatFunc.X
  let U := algebraMap F (RatFunc F) u
  Polynomial.C (5/4) * Polynomial.X^2 + Polynomial.C (-U*(1+x))*Polynomial.X +
    Polynomial.C ((3/4)*x^2+(1/2)*x-1/4)

theorem repeatedConicPolynomial_irreducible (u : F) :
    Irreducible (repeatedConicPolynomial u) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hn : (repeatedConicPolynomial u).natDegree = 2 := by
      apply le_antisymm
      · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro n hn
        have h1 : n ≠ 1 := by omega
        have h2 : n ≠ 2 := by omega
        have h0 : n ≠ 0 := by omega
        simp only [repeatedConicPolynomial,Polynomial.coeff_add,coeff_C_mul,coeff_X_pow,
          coeff_X,coeff_C,if_neg h1,if_neg h2,if_neg h0,if_neg (Ne.symm h1),
          if_neg (Ne.symm h2),if_neg (Ne.symm h0),mul_zero,add_zero]
      · apply Polynomial.le_natDegree_of_ne_zero
        have h : (repeatedConicPolynomial u).coeff 2 = 5/4 := by
          simp only [repeatedConicPolynomial,Polynomial.coeff_add,coeff_C_mul,coeff_X_pow,
            coeff_X,coeff_C]
          norm_num
        rw [h]
        norm_num
    rw [hn]
    decide
  · intro z hz
    apply repeatedConic_no_rational_root u z
    dsimp [Polynomial.IsRoot,repeatedConicPolynomial] at hz
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at hz
    change (5/4 : RatFunc F)*z^2 + (-(algebraMap F (RatFunc F) u)*(1+RatFunc.X))*z +
      ((3/4)*RatFunc.X^2+(1/2)*RatFunc.X-1/4) = 0 at hz
    linear_combination hz

end Vienna08
