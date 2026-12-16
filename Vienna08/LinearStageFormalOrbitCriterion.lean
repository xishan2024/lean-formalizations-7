module
public import Vienna08.FormalOrbitInfinitesimalStationarity
public import Vienna08.RelativeDerivationsSeparate

@[expose] public section
open scoped PowerSeries LaurentSeries RatFunc
namespace Vienna08
attribute [local instance 2000] Ring.toIntAlgebra
variable {K F E : Type*} [Field K] [Field F] [Field E] [CharZero F] [CharZero E]
  [IsAlgClosed K] [Algebra K F] [Algebra F E] [Algebra K E]
  [IsScalarTower K F E]

/-- Local algebraic orbit certificate at the identity. The two first
coefficients, not constant motion along the entire orbit, specify V. -/
def ActualFormalOrbitVelocity (D V : Derivation ℤ E E) (y z : E) : Prop :=
  ∃ Y W Z c : E⟦X⟧, Y*W = 1 ∧
    formalCoefficientDerivation D Z = formalCoefficientDerivation D Y * W + c ∧
    PowerSeries.derivative c = 0 ∧
    IsAlgebraic (RatFunc E) (Y : E⸨X⸩) ∧ IsAlgebraic (RatFunc E) (Z : E⸨X⸩) ∧
    PowerSeries.constantCoeff Y = y ∧ PowerSeries.coeff 1 Y = V y ∧ PowerSeries.coeff 1 Z = V z

/-- Rigidity on a spanning family of genuine local algebraic orbits gives
the linear-stage exclusion in the original coefficient field. -/
theorem linearStage_algebraic_of_actual_orbit_spanning
    (D : Derivation ℤ E E)
    (hconst : ∀ a : E, D a = 0 → a ∈ (algebraMap K E).range)
    {y z : E} (hzY : IsAlgebraic (Algebra.adjoin F ({y} : Set E)) z)
    (hyZ : IsAlgebraic (Algebra.adjoin F ({z} : Set E)) y)
    (S : Set (Derivation ℤ E E))
    (hrel : ∀ V ∈ S, ∀ a : F, V (algebraMap F E a)=0)
    (hSpan : ∀ V : Derivation ℤ E E, (∀ a : F, V (algebraMap F E a)=0) →
      V ∈ Submodule.span E S)
    (hOrbit : ∀ V ∈ S, ActualFormalOrbitVelocity D V y z) :
    IsAlgebraic F y ∧ IsAlgebraic F z := by
  have htransport (u v : E) (hu : IsAlgebraic F u)
      (hv : IsAlgebraic (Algebra.adjoin F ({u} : Set E)) v) : IsAlgebraic F v := by
    let T : IntermediateField F E := IntermediateField.adjoin F ({u} : Set E)
    letI : Algebra.IsAlgebraic F T := IntermediateField.isAlgebraic_adjoin_simple hu.isIntegral
    have hT : IsAlgebraic T v := IntermediateField.isAlgebraic_adjoin_iff.mpr hv
    exact hT.restrictScalars F
  have hy : IsAlgebraic F y := by
    by_contra hY
    have hZ : Transcendental F z := fun hz => hY (htransport z y hz hyZ)
    apply hY
    apply algebraic_of_relative_derivation_generators_vanish hSpan
    intro V hV
    obtain ⟨Y,W,Z,c,hW,h,hc,hYa,hZa,h0,h1,h2⟩ := hOrbit V hV
    exact (formalOrbit_infinitesimal_stationary D V hconst
      (show Transcendental F y from hY) hZ hzY hyZ (hrel V hV)
      hW h hc hYa hZa h0 h1 h2).1
  exact ⟨hy,htransport y z hy hzY⟩

#print axioms linearStage_algebraic_of_actual_orbit_spanning
end Vienna08
