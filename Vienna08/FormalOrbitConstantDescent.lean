module
public import Vienna08.FormalOrbitMixedDerivative

@[expose] public section
open scoped PowerSeries
namespace Vienna08
variable {C E : Type*} [Field C] [Field E] [Algebra C E]

/-- A power series with absolutely constant coefficients descends to the
power-series ring of the absolute constant field. -/
theorem formalSeries_descend_absolute_constants (D : Derivation ℤ E E)
    (hconst : ∀ a : E, D a = 0 → a ∈ (algebraMap C E).range)
    (f : E⟦X⟧) (h : ∀ n, D (PowerSeries.coeff n f) = 0) :
    ∃ g : C⟦X⟧, PowerSeries.map (algebraMap C E) g = f := by
  classical
  choose a ha using fun n => hconst _ (h n)
  refine ⟨PowerSeries.mk a,PowerSeries.ext fun n => ?_⟩
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk,ha]

theorem formalOrbit_logarithmic_error_descends
    (D : Derivation ℤ E E)
    (hconst : ∀ a : E, D a = 0 → a ∈ (algebraMap C E).range)
    {Y W Z c : E⟦X⟧} (hW : Y*W = 1)
    (h : formalCoefficientDerivation D Z = formalCoefficientDerivation D Y * W + c)
    (hc : PowerSeries.derivative c = 0) :
    ∃ g : C⟦X⟧, PowerSeries.map (algebraMap C E) g =
      PowerSeries.derivative Z - PowerSeries.derivative Y * W :=
  formalSeries_descend_absolute_constants D hconst _
    (formalOrbit_logarithmic_error_constant_coeffs D hW h hc)

#print axioms formalOrbit_logarithmic_error_descends
end Vienna08
