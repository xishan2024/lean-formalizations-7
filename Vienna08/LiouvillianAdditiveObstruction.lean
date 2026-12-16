module
public import Vienna08.ParameterExchange
public import Vienna08.RepeatedGermTranscendence

@[expose] public section

open Polynomial Differential
open scoped RatFunc

namespace Vienna08

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
variable [Differential E]

theorem algebraic_deriv_zero_of_const_coeffs {w : E} (hw : IsAlgebraic F w)
    (hc : ∀ c : F, ((algebraMap F E) c)′ = 0) : w′ = 0 := by
  by_contra hn
  exact transcendental_of_nonzero_const_deriv hn hc hw

theorem evalRatFunc_deriv_zero_of_const {y : E} (hy : Transcendental F y) (hd : y′ = 0)
    (hc : ∀ c : F, ((algebraMap F E) c)′ = 0) (q : RatFunc F) :
    (evalTranscendentalRatFunc y hy q)′ = 0 := by
  let e := evalTranscendentalRatFunc y hy
  letI : Differential F := ⟨0⟩
  letI : DifferentialAlgebra F E := ⟨fun c => by rw [hc]; change 0 = algebraMap F E 0; rw [map_zero]⟩
  have hp (p : F[X]) : (e (algebraMap F[X] (RatFunc F) p))′ = 0 := by
    change (evalTranscendentalRatFunc y hy (algebraMap F[X] (RatFunc F) p))′ = 0
    rw [evalTranscendentalRatFunc_polynomial,deriv_aeval_eq,hd,mul_zero,add_zero]
    have h0 : Differential.mapCoeffs p = 0 := by
      ext n
      rw [Differential.coeff_mapCoeffs,coeff_zero]
      rfl
    rw [h0,map_zero]
  induction q using RatFunc.induction_on' with
  | _ p q hq =>
    change (e (RatFunc.mk p q))′ = 0
    rw [RatFunc.mk_eq_div,map_div₀,Derivation.leibniz_div,hp,hp]
    simp

/-- Relative derivative cannot vanish on a nonconstant y algebraic
over the moving rational parameter t: algebraic exchange would make
t algebraic over the resulting constant rational field. -/
theorem nonconstant_deriv_ne_of_algebraic_over_moving {t y : E}
    (ht : t′ ≠ 0) (hy : Transcendental F y)
    (hyt : IsAlgebraic (Algebra.adjoin F ({t} : Set E)) y)
    (hc : ∀ c : F, ((algebraMap F E) c)′ = 0) : y′ ≠ 0 := by
  intro hz
  have htA := isAlgebraic_exchange_singleton hy hyt
  have htR := isAlgebraic_ratFunc_of_adjoin hy (IntermediateField.isAlgebraic_adjoin_iff.mpr htA)
  letI : Algebra (RatFunc F) E := (evalTranscendentalRatFunc y hy).toRingHom.toAlgebra
  apply ht
  apply algebraic_deriv_zero_of_const_coeffs htR
  exact evalRatFunc_deriv_zero_of_const hy hz hc

/-- The single additive primitive stage is impossible for a nonconstant
logarithmic pair algebraic over its new parameter. This is relative to
the preceding coefficient field, and uses no global valuation theorem. -/
theorem additive_first_stage_log_pair_impossible {t y z : E}
    (ht : t′ = 1) (hy : Transcendental F y)
    (hyt : IsAlgebraic (Algebra.adjoin F ({t} : Set E)) y)
    (hzt : IsAlgebraic (Algebra.adjoin F ({t} : Set E)) z)
    (hc : ∀ c : F, ((algebraMap F E) c)′ = 0)
    {c : F} (hlog : z′ = y′/y + algebraMap F E c) : False := by
  let w := z-algebraMap F E c*t
  have hw : w′ = y′/y := by
    change (z-algebraMap F E c*t)′ = y′/y
    rw [map_sub,hlog,Derivation.leibniz,hc,ht,smul_eq_mul,smul_eq_mul,mul_one,mul_zero,
      add_zero,add_sub_cancel_right]
  have hwa : IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w := by
    have hC : IsAlgebraic (Algebra.adjoin F ({t} : Set E)) (algebraMap F E c) :=
      isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F ({t} : Set E)) c)
    have hT : IsAlgebraic (Algebra.adjoin F ({t} : Set E)) t :=
      isAlgebraic_algebraMap (⟨t,Algebra.subset_adjoin (Set.mem_singleton _)⟩ :
        Algebra.adjoin F ({t} : Set E))
    exact hzt.sub (hC.mul hT)
  have hdy := nonconstant_deriv_ne_of_algebraic_over_moving (by rw [ht]; exact one_ne_zero) hy hyt hc
  apply logDerivative_not_algebraic_over_parameter hy hdy hc hw
  exact isAlgebraic_ratFunc_of_adjoin hy
    (IntermediateField.isAlgebraic_adjoin_iff.mpr (isAlgebraic_transfer_singleton hy hyt hwa))

end Vienna08
