module
public import Vienna08.RepeatedConicIrreducible
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

open HahnSeries
open scoped LaurentSeries RatFunc

namespace Vienna08

variable {F : Type*} [Field F] [CharZero F]

theorem repeatedConic_tangent_param_identity (u t x : F) :
    (5/4)*(t*(1+x))^2-u*(1+x)*(t*(1+x))+(3/4)*x^2+(1/2)*x-1/4 =
      (1+x)*((3/4+(5/4)*t^2-u*t)*(1+x)-1) := by ring

noncomputable def repeatedCoverD {F : Type*} [Field F] (u t : F) : F :=
  3/4+(5/4)*t^2-u*t

noncomputable def repeatedCoverN {F : Type*} [Field F] (u t : F) : F :=
  (1-repeatedCoverD u t)^2+t^2

theorem repeatedCoverN_factor {F : Type*} [Field F] [CharZero F] (u t i : F) (hi : i^2 = -1) :
    repeatedCoverN u t =
      ((-5/4)*t^2+(u+i)*t+1/4)*((-5/4)*t^2+(u-i)*t+1/4) := by
  unfold repeatedCoverN repeatedCoverD
  linear_combination t^2 * hi

theorem repeatedCoverN_one_simple_factor [IsAlgClosed F] {u i : F}
    (hi : i^2 = -1) (hD : (u+i)^2+5/4 ≠ 0) :
    ∃ t : F, (-5/4)*t^2+(u+i)*t+1/4 = 0 ∧
      2*(-5/4)*t+(u+i) ≠ 0 ∧ (-5/4)*t^2+(u-i)*t+1/4 ≠ 0 := by
  have hA : (-5/4 : F) ≠ 0 := by norm_num
  have hs : ∃ s : F, discrim (-5/4) (u+i) (1/4) = s*s := by
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (-5/4) (u+i) (1/4)) (n := 2) (by decide)
    exact ⟨s,by simpa only [pow_two] using hs.symm⟩
  obtain ⟨t,ht⟩ := exists_quadratic_eq_zero hA hs
  rw [← pow_two] at ht
  refine ⟨t,ht,?_,?_⟩
  · intro he
    apply hD
    have hh := discrim_eq_sq_of_quadratic_eq_zero (a := (-5/4 : F)) (b := u+i) (c := 1/4) (by simpa only [pow_two] using ht)
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hh
    unfold discrim at hh
    linear_combination hh
  · intro he
    have hti : 2*i*t = 0 := by linear_combination ht-he
    have hi' : i ≠ 0 := by intro h; simp [h] at hi
    have ht0 : t = 0 := (mul_eq_zero.mp hti).resolve_left (mul_ne_zero (by norm_num) hi')
    rw [ht0] at ht
    norm_num at ht

theorem laurent_quadratic_regular_order {c b a : F} (hc : c ≠ 0) :
    (HahnSeries.C c + single 1 b + single 2 a : F⸨X⸩).order = 0 := by
  let Q : F⸨X⸩ := HahnSeries.C c + single 1 b + single 2 a
  have hq₀ : Q.coeff 0 = c := by simp [Q,HahnSeries.C_apply]
  have hn : Q.coeff 0 ≠ 0 := hq₀ ▸ hc
  apply le_antisymm (order_le_of_coeff_ne_zero hn)
  by_contra! h
  have h0 : Q.order ≠ 0 := h.ne
  have h1 : Q.order ≠ 1 := by omega
  have h2 : Q.order ≠ 2 := by omega
  have hz : Q.coeff Q.order = 0 := by
    change ((single 0 c + single 1 b + single 2 a : F⸨X⸩).coeff Q.order) = 0
    simp only [coeff_add', Pi.add_apply,coeff_single_of_ne h0,coeff_single_of_ne h1,
      coeff_single_of_ne h2,add_zero]
  exact (ne_zero_of_coeff_ne_zero hn) (coeff_order_eq_zero.mp hz)

theorem laurent_quadratic_simple_order {b a : F} (hb : b ≠ 0) :
    (single 1 b + single 2 a : F⸨X⸩).order = 1 := by
  let T : F⸨X⸩ := single 1 1
  let V : F⸨X⸩ := HahnSeries.C b + single 1 a
  have hv : V.order = 0 := by
    simpa [V] using (laurent_quadratic_regular_order (a := 0) (b := a) hb)
  have hn : V ≠ 0 := by
    apply ne_zero_of_coeff_ne_zero (g := 0)
    simpa [V,HahnSeries.C_apply] using hb
  have he : (single 1 b + single 2 a : F⸨X⸩) = T*V := by
    dsimp [T,V]
    rw [mul_add,HahnSeries.C_apply,single_mul_single,single_mul_single]
    simp
  rw [he,order_mul (single_ne_zero one_ne_zero) hn,order_single one_ne_zero,hv,add_zero]

theorem laurent_quadratic_expand (a b c t : F) :
    let T : F⸨X⸩ := single 1 1
    let j := algebraMap F F⸨X⸩
    j a * (T+j t)^2 + j b*(T+j t) + j c =
      HahnSeries.C (a*t^2+b*t+c) + single 1 (2*a*t+b) + single 2 a := by
  let T : F⸨X⸩ := single 1 1
  let j := algebraMap F F⸨X⸩
  change j a * (T+j t)^2 + j b*(T+j t) + j c = _
  have h₁ (v : F) : single 1 v = j v * T := by
    rw [laurent_algebraMap_C,HahnSeries.C_apply]
    change single 1 v = single 0 v * single 1 1
    rw [single_mul_single,zero_add,mul_one]
  have h₂ : (single 2 a : F⸨X⸩) = j a * T^2 := by
    rw [laurent_algebraMap_C,HahnSeries.C_apply,pow_two]
    change single 2 a = single 0 a * (single 1 1 * single 1 1)
    rw [single_mul_single,single_mul_single]
    norm_num
  rw [h₁,h₂,← laurent_algebraMap_C,map_add,map_add,map_mul,map_mul,map_pow,map_add,map_mul,map_mul,map_ofNat]
  ring

theorem repeatedCoverN_not_square [IsAlgClosed F] {u i : F}
    (hi : i^2 = -1) (hD : (u+i)^2+5/4 ≠ 0) (s : RatFunc F) :
    repeatedCoverN (algebraMap F (RatFunc F) u) RatFunc.X ≠ s^2 := by
  obtain ⟨t,ht,hDt,hOther⟩ := repeatedCoverN_one_simple_factor hi hD
  let T : F⸨X⸩ := single 1 1
  let j := algebraMap F F⸨X⸩
  have hT : Transcendental F (T+j t) := by
    intro ha
    apply laurent_single_one_transcendental (F := F)
    have hsub := ha.sub (isAlgebraic_algebraMap (A := F⸨X⸩) t)
    change IsAlgebraic F (T+j t-j t) at hsub
    rwa [add_sub_cancel_right] at hsub
  let e := evalTranscendentalRatFunc (T+j t) hT
  let U := algebraMap F (RatFunc F) u
  let I := algebraMap F (RatFunc F) i
  let X := (RatFunc.X : RatFunc F)
  let a := (-5/4 : F)
  let c := (1/4 : F)
  let P := algebraMap F (RatFunc F) a * X^2 +
    (U+I)*X + algebraMap F (RatFunc F) c
  let Q := algebraMap F (RatFunc F) a * X^2 +
    (U-I)*X + algebraMap F (RatFunc F) c
  have heX : e X = T+j t := evalTranscendentalRatFunc_X _ _
  have heU : e U = j u := e.commutes u
  have heI : e I = j i := e.commutes i
  have hi' : I^2 = -1 := by
    dsimp [I]; rw [← map_pow,hi,map_neg,map_one]
  have hPQ : repeatedCoverN U X = P*Q := by
    rw [repeatedCoverN_factor U X I hi']
    simp only [P,Q,a,c,map_div₀,map_neg,map_ofNat,map_one]
  have hPe : e P = single 1 (2*a*t+(u+i)) + single 2 a := by
    dsimp only [P]
    rw [map_add,map_add,map_mul,map_pow,heX,map_mul,map_add]
    simp only [e.commutes,heU,heI,heX]
    change j a*(T+j t)^2+(j u+j i)*(T+j t)+j c = _
    rw [← map_add,laurent_quadratic_expand]
    change HahnSeries.C (a*t^2+(u+i)*t+c) + single 1 (2*a*t+(u+i)) + single 2 a = _
    rw [show a*t^2+(u+i)*t+c=0 from ht, map_zero,zero_add]
  have hQe : e Q =
      HahnSeries.C (a*t^2+(u-i)*t+c) + single 1 (2*a*t+(u-i)) + single 2 a := by
    dsimp only [Q]
    rw [map_add,map_add,map_mul,map_pow,heX,map_mul,map_sub]
    simp only [e.commutes,heU,heI,heX]
    change j a*(T+j t)^2+(j u-j i)*(T+j t)+j c = _
    rw [← map_sub,laurent_quadratic_expand]
  have hp' : (e P).order = 1 := hPe ▸ laurent_quadratic_simple_order hDt
  have hq' : (e Q).order = 0 := hQe ▸ laurent_quadratic_regular_order hOther
  have hp₀ : e P ≠ 0 := by intro h; rw [h,order_zero] at hp'; omega
  have hq₀ : e Q ≠ 0 := by
    rw [hQe]
    apply ne_zero_of_coeff_ne_zero (g := 0)
    have hh : (HahnSeries.C (a*t^2+(u-i)*t+c) + single 1 (2*a*t+(u-i)) +
        single 2 a : F⸨X⸩).coeff 0 = a*t^2+(u-i)*t+c := by simp [HahnSeries.C_apply]
    rw [hh]
    exact hOther
  intro he
  have he' := congrArg e (hPQ.symm.trans he)
  rw [map_mul,map_pow] at he'
  have hs : e s ≠ 0 := by
    intro h; rw [h,zero_pow (by decide : 2 ≠ 0)] at he'
    exact mul_ne_zero hp₀ hq₀ he'
  have ho := congrArg HahnSeries.order he'
  rw [order_mul hp₀ hq₀,hp',hq',pow_two,order_mul hs hs] at ho
  omega

theorem repeatedCover_discrim_ne_of_transcendental {K : Type*} [Field K] [Algebra K F]
    {u i : F} (hu : Transcendental K u) (hi : i^2 = -1) : (u+i)^2+5/4 ≠ 0 := by
  have hiA : IsAlgebraic K i := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [hi]
    exact isAlgebraic_one.neg
  intro hz
  apply hu
  have hsum : IsAlgebraic K (u+i) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    have he : (u+i)^2 = -(5/4 : F) := by linear_combination hz
    rw [he]
    have h := isAlgebraic_algebraMap (A := F) (-(5/4 : K))
    simpa only [map_neg,map_div₀,map_ofNat] using h
  simpa using hsum.sub hiA

theorem repeatedCoverD_ne_zero (u : F) :
    repeatedCoverD (algebraMap F (RatFunc F) u) RatFunc.X ≠ 0 := by
  let p : Polynomial F := Polynomial.C (3/4) + Polynomial.C (5/4)*Polynomial.X^2 -
    Polynomial.C u*Polynomial.X
  have hp : p ≠ 0 := by
    intro he
    have hf : p.coeff 2 = 5/4 := by
      dsimp only [p]
      simp only [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]
      norm_num
    rw [he,Polynomial.coeff_zero] at hf
    norm_num at hf
  intro hz
  have he : Polynomial.aeval (RatFunc.X : RatFunc F) p = 0 := by
    simpa only [p,Polynomial.aeval_C,Polynomial.aeval_X,map_add,map_sub,map_mul,map_pow,
      map_div₀,map_ofNat,repeatedCoverD] using hz
  exact hp ((transcendental_iff_injective.mp RatFunc.transcendental_X) (he.trans (map_zero _).symm))

/-- The radicand on the rational conic chart is nonsquare over every
algebraically closed extension of the coefficient field in which u remains
transcendental over the constants. -/
theorem repeatedCover_radicand_not_square {K : Type*} [Field K] [Algebra K F] [IsAlgClosed F]
    {u : F} (hu : Transcendental K u) (r : RatFunc F) :
    let d := repeatedCoverD (algebraMap F (RatFunc F) u) RatFunc.X
    (1/d-1)^2 + (RatFunc.X/d)^2 ≠ r^2 := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) (n := 2) (by decide)
  let d := repeatedCoverD (algebraMap F (RatFunc F) u) RatFunc.X
  have hd : d ≠ 0 := repeatedCoverD_ne_zero u
  change (1/d-1)^2 + (RatFunc.X/d)^2 ≠ r^2
  intro hr
  apply repeatedCoverN_not_square hi (repeatedCover_discrim_ne_of_transcendental hu hi) (r*d)
  have h := congrArg (fun z : RatFunc F => z*d^2) hr
  change ((1/d-1)^2+(RatFunc.X/d)^2)*d^2 = r^2*d^2 at h
  have hleft : ((1/d-1)^2+(RatFunc.X/d)^2)*d^2 = (1-d)^2+RatFunc.X^2 := by
    field_simp [hd]
  rw [hleft] at h
  change (1-d)^2+RatFunc.X^2 = (r*d)^2
  rwa [mul_pow]

theorem repeatedCover_quadratic_irreducible {K : Type*} [Field K] [Algebra K F] [IsAlgClosed F]
    {u : F} (hu : Transcendental K u) :
    let d := repeatedCoverD (algebraMap F (RatFunc F) u) RatFunc.X
    Irreducible ((Polynomial.X : Polynomial (RatFunc F))^2 -
      Polynomial.C ((1/d-1)^2+(RatFunc.X/d)^2)) := by
  let d := repeatedCoverD (algebraMap F (RatFunc F) u) RatFunc.X
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Polynomial.natDegree_X_pow_sub_C]
    decide
  · intro r hr
    apply repeatedCover_radicand_not_square hu r
    have hh := hr
    unfold Polynomial.IsRoot at hh
    rw [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
      sub_eq_zero] at hh
    exact hh.symm

end Vienna08
