module
public import Vienna08.FormalAlgebraicOrbitBranch
public import Mathlib.RingTheory.Derivation.Basic
public import Vienna08.LiouvillianAdditiveObstruction

@[expose] public section
open scoped PowerSeries
namespace Vienna08

variable {E : Type*} [Field E]

/-- The first coefficient of an orbit reducing to the identity is a derivation
on the actual coefficient field. -/
noncomputable def formalOrbit_infinitesimal (e : E →+* E⟦X⟧)
    (he : ∀ a, PowerSeries.constantCoeff (e a) = a) : Derivation ℤ E E :=
  Derivation.mk'
    ((PowerSeries.coeff (R:=E) 1).toAddMonoidHom.comp e.toAddMonoidHom).toIntLinearMap
    (fun a b => by
      change PowerSeries.coeff 1 (e (a*b)) =
        a * PowerSeries.coeff 1 (e b) + b * PowerSeries.coeff 1 (e a)
      rw [map_mul,PowerSeries.coeff_one_mul,he,he]
      ring)

@[simp] theorem formalOrbit_infinitesimal_apply (e : E →+* E⟦X⟧)
    (he : ∀ a, PowerSeries.constantCoeff (e a) = a) (a : E) :
    formalOrbit_infinitesimal e he a = PowerSeries.coeff 1 (e a) := rfl

variable {L : Type*} [Field L] [CharZero L] [Algebra L E]

/-- A derivative comparison checked on the base determines the comparison on
every algebraic element, regardless of the chosen lifted orbit. -/
theorem formalOrbit_infinitesimal_eq_of_agrees_on_base
    (e : E →+* E⟦X⟧) (he : ∀ a, PowerSeries.constantCoeff (e a) = a)
    (D : Derivation ℤ E E)
    (hD : ∀ a : L, PowerSeries.coeff 1 (e (algebraMap L E a)) = D (algebraMap L E a))
    {x : E} (hx : IsAlgebraic L x) : PowerSeries.coeff 1 (e x) = D x := by
  let V := formalOrbit_infinitesimal e he - D
  letI : Differential E := ⟨V⟩
  have hb (a : L) : V (algebraMap L E a) = 0 := by
    change PowerSeries.coeff 1 (e (algebraMap L E a)) - D (algebraMap L E a) = 0
    exact sub_eq_zero.mpr (hD a)
  have hz : V x = 0 := algebraic_deriv_zero_of_const_coeffs hx hb
  exact sub_eq_zero.mp (show PowerSeries.coeff 1 (e x) - D x = 0 from hz)

/-- Lift a base arc to a finite separable coefficient extension while
realizing the prescribed first-order derivation on the entire extension. -/
theorem formalOrbit_lift_realizing_derivation [FiniteDimensional L E]
    [Algebra.IsSeparable L E] (σ : L →+* E⟦X⟧)
    (hσ : ∀ a, PowerSeries.constantCoeff (σ a) = algebraMap L E a)
    (D : Derivation ℤ E E)
    (hD : ∀ a, PowerSeries.coeff 1 (σ a) = D (algebraMap L E a)) :
    ∃ e : E →+* E⟦X⟧, (∀ a : L,e (algebraMap L E a)=σ a) ∧
      (∀ b : E, PowerSeries.constantCoeff (e b)=b) ∧
      ∀ b : E, PowerSeries.coeff 1 (e b) = D b := by
  obtain ⟨e,hb,he⟩ := formalOrbit_lift_separable σ hσ
  exact ⟨e,hb,he,fun b => formalOrbit_infinitesimal_eq_of_agrees_on_base e he D
    (fun a => by rw [hb a]; exact hD a) (Algebra.IsAlgebraic.isAlgebraic b)⟩

#print axioms formalOrbit_lift_realizing_derivation
end Vienna08
