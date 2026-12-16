module
public import Mathlib.FieldTheory.AlgebraicClosure
public import Vienna08.FormalAlgebraicOrbitBranch

@[expose] public section
open scoped PowerSeries
namespace Vienna08

variable {K L E B : Type*} [Field K] [Field L] [Field E] [Field B]
  [Algebra L E] [Algebra K B]

/-- If the transformed base lies in the relative algebraic closure, then
a transformed field algebraic over the base also lies in that closure. -/
theorem orbit_algebraic_of_base (e : E →+* B)
    (hs : ∀ a : L, IsAlgebraic K (e (algebraMap L E a)))
    {x : E} (hx : IsAlgebraic L x) : IsAlgebraic K (e x) := by
  let A := algebraicClosure K B
  let f : L →+* A :=
    (e.comp (algebraMap L E)).codRestrict A.toSubfield.toSubring
      (fun a => mem_algebraicClosure_iff.mpr (hs a))
  have h : IsAlgebraic A (e x) := hx.ringHom_of_comp_eq f e f.injective rfl
  by_contra hn
  exact ((Algebra.IsAlgebraic.transcendental_iff K A).mp hn) h

/-- A formal orbit lifted from a finite separable extension is algebraic
in a fraction-field chart if the base orbit is algebraic there. -/
theorem formal_orbit_lift_algebraic [CharZero L] [FiniteDimensional L E]
    [Algebra.IsSeparable L E] (σ : L →+* E⟦X⟧)
    (hσ : ∀ a, PowerSeries.constantCoeff (σ a) = algebraMap L E a)
    (j : E⟦X⟧ →+* B) (ha : ∀ a : L, IsAlgebraic K (j (σ a))) :
    ∃ e : E →+* E⟦X⟧, (∀ a : L,e (algebraMap L E a)=σ a) ∧
      (∀ b : E, PowerSeries.constantCoeff (e b)=b) ∧
      ∀ b : E, IsAlgebraic K (j (e b)) := by
  obtain ⟨e,h,e0⟩ := formalOrbit_lift_separable σ hσ
  exact ⟨e,h,e0,fun b => orbit_algebraic_of_base (j.comp e)
    (fun a => by change IsAlgebraic K (j (e (algebraMap L E a))); rw [h]; exact ha a)
    (Algebra.IsAlgebraic.isAlgebraic b)⟩

#print axioms formal_orbit_lift_algebraic
end Vienna08
