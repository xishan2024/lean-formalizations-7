module

public import Vienna08.LocalLogResidue
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

open HahnSeries
open scoped PowerSeries LaurentSeries

namespace Vienna08

variable {K : Type*} [Field K] [CharZero K]

theorem laurentDerivative_coe_powerSeries (f : K⟦X⟧) :
    LaurentSeries.derivative K (f : K⸨X⸩) =
      ((PowerSeries.derivative (R := K) f : K⟦X⟧) : K⸨X⸩) := by
  ext n
  rw [laurent_derivative_coeff]
  by_cases h : 0 ≤ n
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [show (k : ℤ) + 1 = ((k+1 : ℕ) : ℤ) by push_cast; rfl]
    rw [LaurentSeries.coeff_coe_powerSeries f (k+1),
      LaurentSeries.coeff_coe_powerSeries _ k, PowerSeries.coeff_derivative]
    push_cast
    ring
  · have h' : n < 0 := lt_of_not_ge h
    rw [PowerSeries.coeff_coe (PowerSeries.derivative f), ite_eq_left h']
    rcases lt_or_eq_of_le (show n+1 ≤ 0 by omega) with hn | hn
    · rw [PowerSeries.coeff_coe f, ite_eq_left hn, mul_zero]
    · rw [hn, Int.cast_zero, zero_mul]

theorem laurentDerivative_single_mul (a : ℤ) (f : K⸨X⸩) :
    LaurentSeries.derivative K (single a 1 * f) =
      single a 1 * LaurentSeries.derivative K f + single (a-1) (a : K) * f := by
  ext n
  simp only [laurent_derivative_coeff, coeff_add', Pi.add_apply, coeff_single_mul, one_mul]
  rw [show n+1-a = n-(a-1) by omega, show n-a+1 = n-(a-1) by omega]
  push_cast
  ring

theorem laurentDerivative_mul (f g : K⸨X⸩) :
    LaurentSeries.derivative K (f*g) =
      f * LaurentSeries.derivative K g + g * LaurentSeries.derivative K f := by
  let a := f.order
  let b := g.order
  let F := f.powerSeriesPart
  let G := g.powerSeriesPart
  have hf : single a 1 * (F : K⸨X⸩) = f := f.single_order_mul_powerSeriesPart
  have hg : single b 1 * (G : K⸨X⸩) = g := g.single_order_mul_powerSeriesPart
  have hfg : (single a 1 * (F : K⸨X⸩)) * (single b 1 * (G : K⸨X⸩)) =
      single (a+b) 1 * ((F*G : K⟦X⟧) : K⸨X⸩) := by
    rw [PowerSeries.coe_mul, show single (a+b) (1 : K) = single a 1 * single b 1 by
      rw [single_mul_single, one_mul]]
    ring
  rw [← hf, ← hg, hfg, laurentDerivative_single_mul, laurentDerivative_coe_powerSeries,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.coe_add, PowerSeries.coe_mul,
    PowerSeries.coe_mul, laurentDerivative_single_mul, laurentDerivative_single_mul,
    laurentDerivative_coe_powerSeries, laurentDerivative_coe_powerSeries,
    Int.cast_add, HahnSeries.single_add, PowerSeries.coe_mul]
  rw [show single (a+b) (1 : K) = single a 1 * single b 1 by rw [single_mul_single, one_mul],
    show single (a+b-1) (a : K) = single b 1 * single (a-1) (a : K) by
      rw [single_mul_single, one_mul, show b+(a-1) = a+b-1 by omega],
    show single (a+b-1) (b : K) = single a 1 * single (b-1) (b : K) by
      rw [single_mul_single, one_mul, show a+(b-1) = a+b-1 by omega]]
  ring

end Vienna08
