module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped PowerSeries

namespace Vienna08

/-- A prescribed nonzero constant term chooses a square-root branch of a
formal power series over a characteristic-zero field. -/
theorem powerSeries_squareRoot_with_constant {F : Type*} [Field F] [CharZero F]
    (P : F⟦X⟧) {c : F} (hc : c ≠ 0) (hp : P.constantCoeff = c^2) :
    ∃ Q : F⟦X⟧, Q.constantCoeff = c ∧ Q^2 = P := by
  let S : F⟦X⟧ := PowerSeries.C (c^2)⁻¹ * P - 1
  have hS : S.constantCoeff = 0 := by
    simp only [S, map_sub, map_mul, PowerSeries.constantCoeff_C, hp, map_one]
    rw [inv_mul_cancel₀ (pow_ne_zero _ hc), sub_self]
  have hSubs := PowerSeries.HasSubst.of_constantCoeff_zero' hS
  let B : F⟦X⟧ := PowerSeries.binomialSeries F (1/2 : ℚ)
  let H : F⟦X⟧ →ₐ[F] F⟦X⟧ := PowerSeries.substAlgHom hSubs
  have hB : B^2 = 1 + PowerSeries.X := by
    rw [pow_two, show B*B = PowerSeries.binomialSeries F ((1/2 : ℚ)+(1/2 : ℚ)) by
      exact (PowerSeries.binomialSeries_add (1/2 : ℚ) (1/2 : ℚ)).symm]
    rw [show (1/2 : ℚ)+(1/2 : ℚ) = ((1 : ℕ) : ℚ) by norm_num]
    rw [PowerSeries.binomialSeries_nat,pow_one]
  have hHB : (H B)^2 = 1+S := by
    rw [← map_pow, hB, map_add, map_one]
    congr 1
    change PowerSeries.substAlgHom hSubs (PowerSeries.X : F⟦X⟧) = S
    rw [show PowerSeries.substAlgHom hSubs (PowerSeries.X : F⟦X⟧) = PowerSeries.subst S (PowerSeries.X : F⟦X⟧) from congrFun (PowerSeries.coe_substAlgHom hSubs) _]
    exact PowerSeries.subst_X hSubs
  refine ⟨PowerSeries.C c * H B, ?_, ?_⟩
  · rw [map_mul, PowerSeries.constantCoeff_C]
    rw [show H B = PowerSeries.subst S B from congrFun (PowerSeries.coe_substAlgHom hSubs) B]
    change c * (MvPowerSeries.constantCoeff (PowerSeries.subst S B)) = c
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hS]
    simp [B]
  · rw [mul_pow, hHB, ← map_pow]
    rw [show 1+S = PowerSeries.C (c^2)⁻¹ * P by dsimp [S]; abel]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hc), map_one, one_mul]

end Vienna08
