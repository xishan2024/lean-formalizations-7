module
public import Vienna08.SimpleActualCurvePoint
public import Vienna08.RepeatedCoverPoleEvaluation

@[expose] public section

open HahnSeries Polynomial
open scoped LaurentSeries RatFunc

namespace Vienna08

variable {F : Type*} [Field F] [CharZero F]

noncomputable def simpleHypZ {F : Type*} [Field F] (t : F) : F :=
  (t+(1/10)^2/t)/2

noncomputable def simpleHypW {F : Type*} [Field F] (t : F) : F :=
  (t-(1/10)^2/t)/2

noncomputable def simpleHypConstant {F : Type*} [Field F] (t : F) : F :=
  (3/2)*simpleHypZ t-(1/2)*simpleHypW t-1/4-(5/4)*(1/10)^2

theorem simpleHyp_chart {z w : F} (h : z^2-w^2=(1/10)^2) :
    z+w ≠ 0 ∧ simpleHypZ (z+w)=z ∧ simpleHypW (z+w)=w := by
  have hprod : (z+w)*(z-w) = (1/10 : F)^2 := by linear_combination h
  have hn : z+w ≠ 0 := by
    intro he
    rw [he,zero_mul] at hprod
    norm_num at hprod
  have hq : (1/10 : F)^2/(z+w)=z-w := (div_eq_iff hn).mpr (by rw [mul_comm]; exact hprod.symm)
  refine ⟨hn,?_,?_⟩
  · unfold simpleHypZ; rw [hq]; ring
  · unfold simpleHypW; rw [hq]; ring

theorem simpleHyp_discrim_formula {u t : F} :
    discrim (5/4) (-u) (simpleHypConstant t) =
      (-1/20)*t⁻¹+(u^2+21/16)+(-5/2)*t := by
  unfold discrim simpleHypConstant simpleHypZ simpleHypW
  ring

theorem laurent_order_single_neg_one_add {F : Type*} [Field F] {a b c : F} (ha : a ≠ 0) :
    (single (-1) a+HahnSeries.C b+single 1 c : F⸨X⸩).order = -1 := by
  let q : F⸨X⸩ := single (-1) a+HahnSeries.C b+single 1 c
  have hq : q.coeff (-1) ≠ 0 := by simpa [q,HahnSeries.C_apply] using ha
  apply le_antisymm (order_le_of_coeff_ne_zero hq)
  by_contra! hn
  have h₁ : q.order ≠ -1 := hn.ne
  have h₀ : q.order ≠ 0 := by omega
  have h₂ : q.order ≠ 1 := by omega
  have he : q.coeff q.order = 0 := by
    change (single (-1) a+single 0 b+single 1 c : F⸨X⸩).coeff q.order = 0
    simp only [coeff_add',Pi.add_apply,coeff_single_of_ne h₁,coeff_single_of_ne h₀,
      coeff_single_of_ne h₂,add_zero]
  exact (ne_zero_of_coeff_ne_zero hq) (coeff_order_eq_zero.mp he)

theorem simpleFirstCover_discrim_not_square (u : F) (s : RatFunc F) :
    discrim (5/4) (-(algebraMap F (RatFunc F) u)) (simpleHypConstant RatFunc.X) ≠ s^2 := by
  let T : F⸨X⸩ := single 1 1
  let e := evalTranscendentalRatFunc T laurent_single_one_transcendental
  let j := algebraMap F F⸨X⸩
  have hX : e RatFunc.X = T := evalTranscendentalRatFunc_X _ _
  have hU : e (algebraMap F (RatFunc F) u) = j u := e.commutes _
  have hcoef : e (discrim (5/4) (-(algebraMap F (RatFunc F) u)) (simpleHypConstant RatFunc.X)) =
      single (-1) (-1/20:F)+HahnSeries.C (u^2+21/16)+single 1 (-5/2:F) := by
    rw [simpleHyp_discrim_formula]
    simp only [map_add,map_mul,map_div₀,map_neg,map_one,map_ofNat,map_inv₀,map_pow,hX,hU]
    have hL (a : F) : j a*T⁻¹=single (-1) a := by
      dsimp [j,T]
      rw [laurent_algebraMap_C,HahnSeries.C_apply,HahnSeries.inv_single,inv_one,single_mul_single,
        mul_one,zero_add]
    have hR (a : F) : j a*T=single 1 a := by
      dsimp [j,T]
      rw [laurent_algebraMap_C,HahnSeries.C_apply,single_mul_single,mul_one,zero_add]
    have hs : j (u^2+21/16)=j u^2+21/16 := by dsimp [j]; simp only [map_add,map_pow,map_div₀,map_ofNat]
    rw [show j u^2+21/16 = HahnSeries.C (u^2+21/16) from hs.symm.trans (laurent_algebraMap_C _)]
    have ha : -(1: F⸨X⸩)/20 = j (-1/20) := by dsimp [j]; simp only [map_div₀,map_neg,map_one,map_ofNat]
    have hc : -(5: F⸨X⸩)/2 = j (-5/2) := by dsimp [j]; simp only [map_div₀,map_neg,map_ofNat]
    rw [ha,hc,hL,hR]
    rw [← laurent_algebraMap_C (u^2+21/16 : F),← laurent_algebraMap_C u]
    exact congrArg (fun m : F⸨X⸩ => single (-1) (-1/20 : F) + m + single 1 (-5/2 : F)) hs
  intro he
  have hm := congrArg e he
  rw [hcoef,map_pow] at hm
  have ho := congrArg HahnSeries.order hm
  have he' : e s ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at ho
    rw [laurent_order_single_neg_one_add (by norm_num),order_zero] at ho
    omega
  rw [laurent_order_single_neg_one_add (by norm_num),pow_two,order_mul he' he'] at ho
  omega

theorem simpleFirstCover_irreducible (u : F) :
    let A := simpleHypConstant (RatFunc.X : RatFunc F)
    let U := algebraMap F (RatFunc F) u
    Irreducible (Polynomial.C (5/4) * Polynomial.X^2 + Polynomial.C (-U)*Polynomial.X + Polynomial.C A) := by
  let A := simpleHypConstant (RatFunc.X : RatFunc F)
  let U := algebraMap F (RatFunc F) u
  let p := Polynomial.C (5/4 : RatFunc F)*Polynomial.X^2+Polynomial.C (-U)*Polynomial.X+Polynomial.C A
  change Irreducible p
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hn : p.natDegree = 2 := by
      apply le_antisymm
      · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro n hn
        have h0 : n≠0 := by omega
        have h1 : n≠1 := by omega
        have h2 : n≠2 := by omega
        simp only [p,Polynomial.coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
          if_neg h0,if_neg h1,if_neg h2,if_neg (Ne.symm h0),if_neg (Ne.symm h1),
          if_neg (Ne.symm h2),mul_zero,add_zero]
      · apply Polynomial.le_natDegree_of_ne_zero
        simp only [p,Polynomial.coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
        norm_num
    rw [hn]
    decide
  · intro s hs
    have he : (5/4 : RatFunc F)*(s*s)+(-U)*s+A=0 := by
      unfold Polynomial.IsRoot p at hs
      simpa only [eval_add,eval_mul,eval_pow,eval_C,eval_X,pow_two] using hs
    exact simpleFirstCover_discrim_not_square u _ (discrim_eq_sq_of_quadratic_eq_zero he)

end Vienna08
