module
public import Vienna08.FixedCurveBivariateRelation

@[expose] public section
open HahnSeries Polynomial
open scoped PowerSeries LaurentSeries
namespace Vienna08

variable {K E H : Type*} [Field K] [Field E] [CharZero E] [Field H] [Algebra K E] [Algebra K H] [Algebra E H]
  [IsScalarTower K E H]

/-- Affinely changing a pole's coordinate by coefficient-field constants
preserves its negative order. -/
theorem laurent_affine_pole (z : E⸨X⸩) (hz : z.order<0)
    (a b : E) (ha : a≠0) :
    ((algebraMap E E⸨X⸩ a)*z+algebraMap E E⸨X⸩ b).order<0 := by
  let j := algebraMap E E⸨X⸩
  have hz0 : z≠0 := fun h => by simpa [h] using hz
  have haJ : j a≠0 := (map_ne_zero j).mpr ha
  have hor (r : E) : (j r).order=0 := by
    by_cases hr : r=0
    · simp [hr]
    · rw [LaurentSeries.algebraMap_apply]
      change (HahnSeries.single (0:ℤ) r).order=0
      exact order_single hr
  have h₁ : (j a*z).order<0 := by rwa [order_mul haJ hz0,hor,zero_add]
  have hTop₁ : (j a*z).orderTop < 0 := by
    rw [← order_eq_orderTop_of_ne_zero (mul_ne_zero haJ hz0)]
    exact_mod_cast h₁
  have hTop₂ : 0 ≤ (j b).orderTop := zero_le_orderTop_iff.mpr (hor b).ge
  have hm := orderTop_add_eq_left (hTop₁.trans_le hTop₂)
  by_contra hn
  have hp := zero_le_orderTop_iff.mpr (le_of_not_gt hn)
  rw [hm] at hp
  exact (not_lt_of_ge hp) hTop₁

/-- Multiplication by a nonzero constant and a positive power of
a regular ordinate preserve its normalized residue exactly. -/
theorem laurent_power_residue (y : E⸨X⸩) (hy : 0≤y.order)
    (a : E) (m : ℕ) :
    0 ≤ ((algebraMap E E⸨X⸩ a)*y^m).order ∧
    ((algebraMap E E⸨X⸩ a)*y^m).coeff 0 = a*(y.coeff 0)^m := by
  obtain ⟨Y,hY,hr⟩ := laurent_regular_as_powerSeries y hy
  let j : E⟦X⟧ →+* E⸨X⸩ := HahnSeries.ofPowerSeries ℤ E
  have hp : j (PowerSeries.C a*Y^m) = (algebraMap E E⸨X⸩ a)*y^m := by
    rw [map_mul,map_pow,hY]
    exact congrArg (·*y^m) ((HahnSeries.ofPowerSeries_C a).trans (laurent_algebraMap_C a).symm)
  rw [← hp]
  constructor
  · by_contra h
    let w := j (PowerSeries.C a*Y^m)
    have hw : w≠0 := by
      intro h0
      exact h (by change 0 ≤ w.order; simp [h0])
    have horder : w.order < 0 := lt_of_not_ge h
    have hcoeff : w.coeff w.order ≠ 0 :=
      HahnSeries.coeff_orderTop_ne (order_eq_orderTop_of_ne_zero hw).symm
    apply hcoeff
    change (((PowerSeries.C a*Y^m : E⟦X⟧) : E⸨X⸩)).coeff w.order = 0
    rw [PowerSeries.coeff_coe,if_pos horder]
  · change (j (PowerSeries.C a*Y^m)).coeff ((0:ℕ):ℤ) = _
    rw [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_zero_eq_constantCoeff,map_mul,map_pow,
      PowerSeries.constantCoeff_C,hr]

#print axioms laurent_power_residue
end Vienna08
