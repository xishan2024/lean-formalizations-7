module
public import Vienna08.RelativeExactLogPair

@[expose] public section
open Differential
open scoped RatFunc
namespace Vienna08
variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E] [Differential E]

/-- Mutually algebraic transcendental ordinates cannot have simultaneous
constant logarithmic and additive velocities over the fixed base field. -/
theorem logarithmic_additive_constant_velocity_rigidity {y z : E}
    (hy : Transcendental F y) (hz : Transcendental F z)
    (hzY : IsAlgebraic (Algebra.adjoin F ({y} : Set E)) z)
    (hyZ : IsAlgebraic (Algebra.adjoin F ({z} : Set E)) y)
    (hc : ∀ c : F, ((algebraMap F E) c)′ = 0)
    {a b : F} (hY : y′ = algebraMap F E a * y) (hZ : z′ = algebraMap F E b) :
    y′ = 0 ∧ z′ = 0 := by
  have hstop : y′ = 0 := by
    by_contra hmy
    have hmz := nonconstant_deriv_ne_of_algebraic_over_moving hmy hz hzY hc
    have hy0 : y ≠ 0 := fun h => hy (by simpa only [h] using (isAlgebraic_zero : IsAlgebraic F (0:E)))
    have hb0 : algebraMap F E b ≠ 0 := hZ ▸ hmz
    let w := algebraMap F E (a/b) * z
    have hw : w′ = y′/y := by
      dsimp [w]
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hc,mul_zero,add_zero,hZ,hY,map_div₀]
      field_simp
    let k : F⟮X⟯ →ₐ[F] E := evalTranscendentalRatFunc y hy
    letI : Algebra F⟮X⟯ E := k.toRingHom.toAlgebra
    have hz' : IsAlgebraic F⟮X⟯ z :=
      isAlgebraic_ratFunc_of_adjoin hy (IntermediateField.isAlgebraic_adjoin_iff.mpr hzY)
    have hcoeff : IsAlgebraic F⟮X⟯ (algebraMap F E (a/b)) := by
      have hEq : algebraMap F E (a/b) = algebraMap F⟮X⟯ E (algebraMap F F⟮X⟯ (a/b)) :=
        (k.commutes _).symm
      rw [hEq]
      exact isAlgebraic_algebraMap _
    exact (logDerivative_not_algebraic_over_parameter hy hmy hc hw) (hcoeff.mul hz')
  refine ⟨hstop,?_⟩
  by_contra hmz
  exact (nonconstant_deriv_ne_of_algebraic_over_moving hmz hy hyZ hc) hstop

#print axioms logarithmic_additive_constant_velocity_rigidity
end Vienna08
