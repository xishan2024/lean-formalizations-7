module
public import Vienna08.LiouvillianAdditiveObstruction
public import Vienna08.CommutingLogDeriv
public import Vienna08.LiouvillianMultiplicativeObstruction
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public section

open Differential
open scoped RatFunc

namespace Vienna08

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]

theorem derivations_commute_of_rational_generator
    (D V : Derivation ℤ E E) {t : E} (ht : Transcendental F t)
    (hA : ∀ w : E, IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w)
    (hC : ∀ c : F, D (V (algebraMap F E c)) = V (D (algebraMap F E c)))
    (hT : D (V t) = V (D t)) : Function.Commute D V := by
  let C := ⁅D,V⁆
  letI : Differential E := ⟨C⟩
  have hCt : t′ = 0 := by change C t = 0; rw [Derivation.commutator_apply,hT,sub_self]
  have hCc (c : F) : ((algebraMap F E) c)′ = 0 := by
    change C (algebraMap F E c) = 0
    rw [Derivation.commutator_apply,hC,sub_self]
  intro x
  have hx := isAlgebraic_ratFunc_of_adjoin ht (IntermediateField.isAlgebraic_adjoin_iff.mpr (hA x))
  letI : Algebra (RatFunc F) E := (evalTranscendentalRatFunc t ht).toRingHom.toAlgebra
  have hzero := algebraic_deriv_zero_of_const_coeffs hx (evalRatFunc_deriv_zero_of_const ht hCt hCc)
  change C x = 0 at hzero
  rw [Derivation.commutator_apply,sub_eq_zero] at hzero
  exact hzero

/-- Exclude the first primitive adjunction when the actual derivation on
the preceding field preserves coefficients and has no new constants. -/
theorem additive_first_stage_no_new_constants
    (D V : Derivation ℤ E E) {t y z : E} (ht : Transcendental F t)
    (hy : Transcendental F y)
    (hA : ∀ w : E, IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w)
    (hDC : ∀ c : F, ∃ d : F, D (algebraMap F E c) = algebraMap F E d)
    (hVC : ∀ c : F, V (algebraMap F E c) = 0)
    (hVt : V t = 1) (hDt : ∃ a : F, D t = algebraMap F E a)
    (hconst : ∀ c, D c = 0 → ∃ c₀ : F, algebraMap F E c₀ = c)
    (hlog : D z = D y / y) : False := by
  have hC (c : F) : D (V (algebraMap F E c)) = V (D (algebraMap F E c)) := by
    obtain ⟨d,hd⟩ := hDC c
    rw [hVC,D.map_zero,hd,hVC]
  have hT : D (V t) = V (D t) := by
    obtain ⟨a,ha⟩ := hDt
    rw [hVt,ha,hVC,D.map_one_eq_zero]
  have hc := derivations_commute_of_rational_generator D V ht hA hC hT
  obtain ⟨c,hc'⟩ := commuting_exact_log_relation_constant D V hc hconst hlog
  letI : Differential E := ⟨V⟩
  exact additive_first_stage_log_pair_impossible hVt hy (hA y) (hA z) hVC (sub_eq_iff_eq_add.mp hc'|>.trans (add_comm _ _))

/-- Exclude the first exponential-of-primitive adjunction. The vertical
derivation sends its generator to itself and kills the previous field. -/
theorem multiplicative_first_stage_no_new_constants
    (D V : Derivation ℤ E E) {t y z : E} (ht : Transcendental F t)
    (hy : Transcendental F y) (hz : Transcendental F z)
    (hA : ∀ w : E, IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w)
    (hDC : ∀ c : F, ∃ d : F, D (algebraMap F E c) = algebraMap F E d)
    (hVC : ∀ c : F, V (algebraMap F E c) = 0)
    (hVt : V t = t) (hDt : ∃ a : F, D t = algebraMap F E a*t)
    (hconst : ∀ c, D c = 0 → ∃ c₀ : F, algebraMap F E c₀ = c)
    (hlog : D z = D y / y) : False := by
  have hC (c : F) : D (V (algebraMap F E c)) = V (D (algebraMap F E c)) := by
    obtain ⟨d,hd⟩ := hDC c
    rw [hVC,D.map_zero,hd,hVC]
  have hT : D (V t) = V (D t) := by
    obtain ⟨a,ha⟩ := hDt
    calc
      D (V t) = algebraMap F E a * t := by rw [hVt,ha]
      _ = V (D t) := by
        rw [ha,V.leibniz,hVt,hVC,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  have hc := derivations_commute_of_rational_generator D V ht hA hC hT
  obtain ⟨c,hc'⟩ := commuting_exact_log_relation_constant D V hc hconst hlog
  exact multiplicative_first_stage_log_pair_impossible V ht.ne_zero hy.ne_zero hz hA hVC hVt
    ((sub_eq_iff_eq_add.mp hc').trans (add_comm _ _))

end Vienna08
