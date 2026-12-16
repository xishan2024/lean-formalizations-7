module
public import Vienna08.RepeatedCoverPoleEvaluation
public import Vienna08.LiouvillianAdditiveObstruction

@[expose] public section

open Filter HahnSeries Differential
open scoped LaurentSeries RatFunc

namespace Vienna08

variable {F : Type*} [Field F] [CharZero F]
attribute [local instance 2000] Ring.toIntAlgebra

theorem laurentChartDerivation_single_one :
    laurentChartDerivation F (single 1 1 : F⸨X⸩) = 1 := by
  change LaurentSeries.derivative F (single 1 1) = 1
  ext n
  rw [laurent_derivative_coeff,coeff_one]
  by_cases hn : n = 0
  · subst n; norm_num
  · have he : n+1 ≠ 1 := by omega
    rw [coeff_single_of_ne he, mul_zero, if_neg hn]

theorem laurent_inftyParam_deriv :
    laurentChartDerivation F ((single 1 1 : F⸨X⸩)⁻¹) = -single (-2) 1 := by
  rw [Derivation.leibniz_inv,laurentChartDerivation_single_one,smul_eq_mul,mul_one,
    HahnSeries.inv_single,inv_one,pow_two,single_mul_single,one_mul]
  norm_num

theorem rational_infty_eval_deriv (q : RatFunc F) :
    let θ : F⸨X⸩ := (single 1 1)⁻¹
    let ht : Transcendental F θ := fun hi =>
      laurent_single_one_transcendental (F := F) (IsAlgebraic.inv_iff.mp hi)
    let e := evalTranscendentalRatFunc θ ht
    laurentChartDerivation F (e q) =
      laurentChartDerivation F θ * e (rationalParamDerivation F q) := by
  let θ : F⸨X⸩ := (single 1 1)⁻¹
  let ht : Transcendental F θ := fun hi =>
    laurent_single_one_transcendental (F := F) (IsAlgebraic.inv_iff.mp hi)
  let e := evalTranscendentalRatFunc θ ht
  let D := laurentChartDerivation F
  have hθ : D θ ≠ 0 := by
    rw [laurent_inftyParam_deriv]
    exact neg_ne_zero.mpr (single_ne_zero one_ne_zero)
  letI : Differential F⸨X⸩ := ⟨(D θ)⁻¹ • D⟩
  have hθ' : θ′ = 1 := inv_mul_cancel₀ hθ
  have hc (c : F) : ((algebraMap F F⸨X⸩) c)′ = 0 := by
    change (D θ)⁻¹ * D ((algebraMap F F⸨X⸩) c) = 0
    rw [laurent_algebraMap_C,laurentChartDerivation_C,mul_zero]
  have he := evalTranscendentalRatFunc_derivative ht hθ' hc q
  change (D θ)⁻¹ * D (e q) = e (rationalParamDerivation F q) at he
  exact (inv_mul_eq_iff_eq_mul₀ hθ).mp he

/-- A sum of rational logarithmic derivatives cannot be a nonzero constant:
after inversion of the parameter, the constant differential has a double
pole but each logarithmic differential has at worst a simple pole. -/
theorem rational_sum_logDerivs_ne_const (f g : RatFunc F) (a b : F) (hb : b ≠ 0) :
    rationalParamDerivation F f / f + algebraMap F (RatFunc F) a *
        (rationalParamDerivation F g / g) ≠ algebraMap F (RatFunc F) b := by
  let θ : F⸨X⸩ := (single 1 1)⁻¹
  let ht : Transcendental F θ := fun hi =>
    laurent_single_one_transcendental (F := F) (IsAlgebraic.inv_iff.mp hi)
  let e := evalTranscendentalRatFunc θ ht
  let D := laurentChartDerivation F
  intro he
  have h := congrArg e he
  rw [map_add,map_mul,map_div₀,map_div₀,e.commutes,e.commutes] at h
  have hf : D (e f)/(e f) = D θ*(e (rationalParamDerivation F f)/e f) := by
    rw [rational_infty_eval_deriv,mul_div_assoc]
  have hg : D (e g)/(e g) = D θ*(e (rationalParamDerivation F g)/e g) := by
    rw [rational_infty_eval_deriv,mul_div_assoc]
  have hz : D (e f)/(e f) + a • (D (e g)/(e g)) =
      (algebraMap F F⸨X⸩ b) * D θ := by
    rw [hf,hg,← HahnSeries.C_mul_eq_smul,← laurent_algebraMap_C]
    linear_combination (D θ)*h
  have hzero := congrArg (fun v : F⸨X⸩ => v.coeff (-2)) hz
  have hL (q : F⸨X⸩) : ((D q)/q).coeff (-2) = 0 :=
    logarithmic_coeff_zero_below_residue q (by norm_num)
  simp only [coeff_add',Pi.add_apply,coeff_smul,hL,smul_zero,add_zero] at hzero
  have hbase : D θ = - single (-2) 1 := laurent_inftyParam_deriv
  rw [hbase,laurent_algebraMap_C,HahnSeries.C_apply,mul_neg,single_mul_single,zero_add,mul_one,
    coeff_neg,coeff_single_same] at hzero
  exact hb (neg_eq_zero.mp hzero.symm)

end Vienna08
