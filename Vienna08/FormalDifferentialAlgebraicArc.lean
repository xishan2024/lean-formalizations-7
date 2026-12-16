module
public import Vienna08.FormalDifferentialOrbitLift
public import Vienna08.SeparableOrbitAlgebraicity

@[expose] public section
open scoped PowerSeries Differential
namespace Vienna08

variable {K L E B : Type*} [Field K] [Field L] [Field E] [Field B]
  [CharZero L] [Algebra L E] [Algebra K B] [FiniteDimensional L E]
  [Algebra.IsSeparable L E] [Differential L] [Differential E] [DifferentialAlgebra L E]

/-- Simultaneously retain a chosen infinitesimal, the differential equation,
and algebraicity over the rational chart in one lifted arc. -/
theorem formal_differential_algebraic_arc_lift
    (σ : L →+* E⟦X⟧) (hσ : ∀ a, PowerSeries.constantCoeff (σ a) = algebraMap L E a)
    (hD : ∀ a : L, formalCoefficientDerivation Differential.deriv (σ a) = σ a′)
    (V : Derivation ℤ E E)
    (hV : ∀ a : L, PowerSeries.coeff 1 (σ a) = V (algebraMap L E a))
    (j : E⟦X⟧ →+* B) (hA : ∀ a : L, IsAlgebraic K (j (σ a))) :
    ∃ e : E →+* E⟦X⟧, (∀ a : L,e (algebraMap L E a)=σ a) ∧
      (∀ b : E, PowerSeries.constantCoeff (e b)=b) ∧
      (∀ b : E, PowerSeries.coeff 1 (e b) = V b) ∧
      (∀ b : E, formalCoefficientDerivation Differential.deriv (e b) = e b′) ∧
      (∀ b : E, IsAlgebraic K (j (e b))) ∧
      ∀ b : E, (V b)′ = V b′ := by
  obtain ⟨e,h,e0,hδ⟩ := formal_differential_orbit_lift σ hσ hD
  have hco (b : E) : PowerSeries.coeff 1 (e b) = V b :=
    formalOrbit_infinitesimal_eq_of_agrees_on_base e e0 V
      (fun a => by rw [h]; exact hV a) (Algebra.IsAlgebraic.isAlgebraic b)
  have halg (b : E) : IsAlgebraic K (j (e b)) := orbit_algebraic_of_base (j.comp e)
    (fun a => by change IsAlgebraic K (j (e (algebraMap L E a))); rw [h]; exact hA a)
    (Algebra.IsAlgebraic.isAlgebraic b)
  refine ⟨e,h,e0,hco,hδ,halg,fun b => ?_⟩
  have hb := congrArg (PowerSeries.coeff (R:=E) 1) (hδ b)
  simpa only [coeff_formalCoefficientDerivation,hco] using hb

#print axioms formal_differential_algebraic_arc_lift
end Vienna08
