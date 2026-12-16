module
public import Mathlib.Algebra.Polynomial.Reverse
public import Vienna08.SimplePoleEmbedding

@[expose] public section
open Polynomial HahnSeries
open scoped PowerSeries LaurentSeries
namespace Vienna08

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- A Laurent germ of nonnegative order is the image of its nonnegative
coefficient power series, with the same residue. -/
theorem laurent_regular_as_powerSeries (u : E⸨X⸩) (hu : 0 ≤ u.order) :
    ∃ U : E⟦X⟧, (U : E⸨X⸩)=u ∧ PowerSeries.constantCoeff U=u.coeff 0 := by
  let U := PowerSeries.mk fun n => u.coeff (n:ℤ)
  refine ⟨U,?_,?_⟩
  · ext k
    by_cases hk : 0 ≤ k
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hk
      simp only [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_mk,U]
    · have h₀ : u.coeff k=0 := by
        by_cases h : u=0
        · simp [h]
        · apply HahnSeries.coeff_eq_zero_of_lt_orderTop
          rw [← order_eq_orderTop_of_ne_zero h]
          exact_mod_cast (lt_of_lt_of_le (lt_of_not_ge hk) hu)
      simpa only [PowerSeries.coeff_coe,lt_of_not_ge hk,ite_true] using h₀.symm
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [U]

/-- At a pole of the second variable of an algebraic plane relation,
the finite first-variable residue is a root of the polynomial's
leading coefficient in the second variable. This avoids extending
places to a common algebraic cover. -/
theorem pole_relation_residue_algebraic (y z : E⸨X⸩)
    (hy : 0 ≤ y.order) (hz : z.order < 0)
    (p : (Polynomial K)[X]) (hp : p≠0)
    (he : p.eval₂ (Polynomial.eval₂RingHom ((algebraMap E E⸨X⸩).comp (algebraMap K E)) y) z=0) :
    IsAlgebraic K (y.coeff 0) := by
  let i : E⟦X⟧ →+* E⸨X⸩ := HahnSeries.ofPowerSeries ℤ E
  have hz0 : z≠0 := fun h => by simpa [h] using hz
  have ho : z⁻¹.order = -z.order := by
    have hh := HahnSeries.order_mul (inv_ne_zero hz0) hz0
    rw [inv_mul_cancel₀ hz0,order_one] at hh
    omega
  have hiord : 0<z⁻¹.order := by omega
  obtain ⟨Y,hY,hY0⟩ := laurent_regular_as_powerSeries y hy
  obtain ⟨T,hT,hT0⟩ := laurent_regular_as_powerSeries z⁻¹ hiord.le
  have ht0 : PowerSeries.constantCoeff T = 0 := by
    rw [hT0]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rw [← order_eq_orderTop_of_ne_zero (inv_ne_zero hz0)]
    exact_mod_cast hiord
  let k : K →+* E := algebraMap K E
  let f := Polynomial.eval₂RingHom ((PowerSeries.C : E →+* E⟦X⟧).comp k) Y
  have hf : i.comp f = Polynomial.eval₂RingHom ((algebraMap E E⸨X⸩).comp k) y := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [f,k,i,LaurentSeries.algebraMap_apply]
    · simpa [f] using hY
  letI : Invertible z := invertibleOfNonzero hz0
  have hz' : p.reverse.eval₂ (i.comp f) (i T) = 0 := by
    rw [hf]
    change p.reverse.eval₂ _ (T : E⸨X⸩) = 0
    rw [hT,← invOf_eq_inv,eval₂_reverse_eq_zero_iff]
    exact he
  have hrev : p.reverse.eval₂ f T=0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
    rw [Polynomial.hom_eval₂,map_zero]
    exact hz'
  have hconst := congrArg (PowerSeries.constantCoeff (R:=E)) hrev
  rw [Polynomial.hom_eval₂,map_zero,ht0,Polynomial.eval₂_at_zero,Polynomial.coeff_zero_reverse] at hconst
  have hc : (PowerSeries.constantCoeff (R:=E)).comp f =
      Polynomial.eval₂RingHom k (y.coeff 0) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [f,k]
    · simpa [f] using hY0
  rw [hc] at hconst
  exact ⟨p.leadingCoeff,leadingCoeff_ne_zero.mpr hp,hconst⟩

#print axioms pole_relation_residue_algebraic
end Vienna08
