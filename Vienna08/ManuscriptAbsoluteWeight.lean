module
public import Vienna08.TiltedSingularReconstruction

@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped MeasureTheory ComplexOrder MatrixOrder
namespace Vienna08

/-- The exact fiber-spliced weight occurring in the manuscript is absolutely
integrable, not just represented by a totalized Bochner integral, whenever
the actual velocity is product-integrable. -/
theorem manuscriptWeight_integrable_of_inverseTiltedVelocity {ρ : Operator}
    (hρ : ρ.PosSemidef) (i : Fin 15)
    (hvel : IntegrableOn (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi (0 : ℝ) ×ˢ initialTiltBall)
      ((volume : Measure ℝ).prod (volume : Measure Coord))) :
    IntegrableOn (fun q => manuscriptWeight ρ q i) (strictDomain pauliBasis) := by
  have hf := integrable_tiltedCoordinateSlice_of_velocity hρ i hvel
  have hi := hf.integral_prod_right
  simpa only [IntegrableOn,integral_tiltedSlice_time] using hi

#print axioms manuscriptWeight_integrable_of_inverseTiltedVelocity
end Vienna08
