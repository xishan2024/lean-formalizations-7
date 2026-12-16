module

public import Vienna08.MatrixPositivity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open scoped ComplexOrder

namespace Vienna08

/-- The straight-line segment from the identity to the matrix being logged. -/
noncomputable def logSegment (A : Operator) (u : ℝ) : Operator :=
  (1 - u) • (1 : Operator) + u • A

theorem logSegment_posDef_psd {A : Operator} (hA : A.PosSemidef)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) : (logSegment A u).PosDef := by
  exact ((Matrix.PosDef.one : (1 : Operator).PosDef).smul
    (sub_pos.mpr hu')).add_posSemidef (hA.smul hu)

theorem logSegment_posDef {A : Operator} (hA : A.PosDef)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : (logSegment A u).PosDef := by
  rcases lt_or_eq_of_le hu.2 with h | rfl
  · exact logSegment_posDef_psd hA.posSemidef hu.1 h
  · simpa [logSegment] using hA

theorem logSegment_isUnit {A : Operator} (hA : A.PosDef)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : IsUnit (logSegment A u) :=
  (logSegment_posDef hA hu).isUnit

theorem continuous_logSegment (A : Operator) : Continuous (logSegment A) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem continuousOn_logSegment_inv {A : Operator} (hA : A.PosDef) :
    ContinuousOn (fun u => (logSegment A u)⁻¹) (Set.Icc (0 : ℝ) 1) := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  have hdet : (logSegment A u).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (logSegment A u)).mp (logSegment_isUnit hA hu)).ne_zero
  have hinv : ContinuousAt Ring.inverse (logSegment A u).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  exact (continuousAt_matrix_inv _ hinv).comp (continuous_logSegment A).continuousAt

/-- Entrywise resolvent representation of the matrix logarithm. -/
noncomputable def resolventLog (A : Operator) : Operator :=
  fun i j => ∫ u in (0 : ℝ)..1, ((A - 1) * (logSegment A u)⁻¹) i j

end Vienna08
