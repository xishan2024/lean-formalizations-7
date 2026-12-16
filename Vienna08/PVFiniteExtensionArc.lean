module
public import Vienna08.PVFormalDirectionSpanning
public import Vienna08.LinearStageFormalOrbitCriterion
public import Vienna08.FormalDifferentialAlgebraicArc

@[expose] public section
open scoped PowerSeries LaurentSeries RatFunc Differential
namespace Vienna08

variable {F L H : Type*} [Field F] [Field L] [Field H] [CharZero L]
  [Algebra F L] [Algebra L H] [Algebra F H] [IsScalarTower F L H]
  [FiniteDimensional L H] [Algebra.IsSeparable L H]
  [Differential L] [Differential H] [DifferentialAlgebra L H]

/-- Actual formal velocities lift through a finite coefficient extension,
with exact agreement on the generating differential field. -/
theorem PV_formalVelocity_extendFinite {v : Derivation ℤ L L}
    (hv : PVFormalDifferentialVelocity F v) :
    ∃ w : Derivation ℤ H H, PVFormalDifferentialVelocity F w ∧
      ∀ a : L,w (algebraMap L H a) = algebraMap L H (v a) := by
  obtain ⟨a,ha,hF,hD,hA,hV⟩ := hv
  let i := algebraMap L H
  let σ : L →+* H⟦X⟧ := (PowerSeries.map i).comp a
  have hσ (x : L) : PowerSeries.constantCoeff (σ x) = i x := by
    change PowerSeries.constantCoeff (PowerSeries.map i (a x)) = i x
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,ha]
  have hcomm (x : L) : formalCoefficientDerivation Differential.deriv (σ x) = σ x′ := by
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (formalCoefficientDerivation Differential.deriv
      (PowerSeries.map i (a x))) = PowerSeries.coeff n (PowerSeries.map i (a x′))
    rw [coeff_formalCoefficientDerivation,PowerSeries.coeff_map,PowerSeries.coeff_map,deriv_algebraMap]
    have hh := congrArg (PowerSeries.coeff (R:=L) n) (hD x)
    rw [coeff_formalCoefficientDerivation] at hh
    exact congrArg i hh
  obtain ⟨e,he,he0,heD⟩ := formal_differential_orbit_lift σ hσ hcomm
  let w := formalFirstCoefficientDerivation e he0
  have heV (x : L) : w (i x) = i (v x) := by
    change PowerSeries.coeff 1 (e (i x)) = i (v x)
    rw [he]
    change PowerSeries.coeff 1 (PowerSeries.map i (a x)) = i (v x)
    rw [PowerSeries.coeff_map,hV]
  refine ⟨w,⟨e,he0,?_,heD,?_,fun _ => rfl⟩,heV⟩
  · intro b
    rw [IsScalarTower.algebraMap_apply F L H,he]
    change PowerSeries.map i (a (algebraMap F L b)) = PowerSeries.C (i (algebraMap F L b))
    rw [hF,PowerSeries.map_C]
  · intro x
    let j : H⟦X⟧ →+* H⸨X⸩ := algebraMap _ _
    apply orbit_algebraic_of_base (K:=RatFunc H) (L:=L) (j.comp e) _ (IsAlgebraic.of_finite L x)
    intro y
    change IsAlgebraic (RatFunc H) (e (i y) : H⸨X⸩)
    rw [he]
    change IsAlgebraic (RatFunc H) ((PowerSeries.map i (a y) : H⟦X⟧) : H⸨X⸩)
    exact laurentCoefficientMap_powerSeries i (a y) ▸ laurentCoefficientMap_isAlgebraic i (hA y)

#print axioms PV_formalVelocity_extendFinite
end Vienna08
