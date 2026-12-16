module

public import Vienna08.EntropyHessianMixed

@[expose] public section

open Matrix Set Filter
open scoped BigOperators ComplexOrder Topology

namespace Vienna08

theorem chartDirection_eq_sub_affine (v : Coord) :
    chartDirection pauliBasis v = affineState pauliBasis v - affineState pauliBasis 0 := by
  have h := affineState_add_direction pauliBasis 0 v 1
  simp only [one_smul, zero_add] at h
  rw [h, add_sub_cancel_left]

theorem chartDirection_isHermitian (v : Coord) : (chartDirection pauliBasis v).IsHermitian := by
  rw [chartDirection_eq_sub_affine]
  exact (hermitian_iff_matrix.mp (affinePauli_hermitian v)).sub
    (hermitian_iff_matrix.mp (affinePauli_hermitian 0))

theorem chartDirection_ne_zero {v : Coord} (hv : v ≠ 0) :
    chartDirection pauliBasis v ≠ 0 := by
  intro he
  rw [chartDirection_eq_sub_affine] at he
  exact hv (affinePauli_injective (sub_eq_zero.mp he))

noncomputable def tiltedSecondDirectional (ρ : Operator) (t : ℝ) (q v w : Coord) : ℝ :=
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  let W := chartDirection pauliBasis w;
  -(dLogMixedMatrix A V W).trace.re -
    (dLogMixedMatrix (partialTranspose A) (partialTranspose V) (partialTranspose W)).trace.re -
    t * (ρ * dLogMixedMatrix A V W).trace.re

theorem tiltedSecondDirectional_symm (ρ : Operator) (t : ℝ) (q v w : Coord) :
    tiltedSecondDirectional ρ t q v w = tiltedSecondDirectional ρ t q w v := by
  dsimp only [tiltedSecondDirectional]
  rw [dLogMixedMatrix_symm _ (chartDirection pauliBasis v) (chartDirection pauliBasis w),
    dLogMixedMatrix_symm _ (partialTranspose (chartDirection pauliBasis v))
      (partialTranspose (chartDirection pauliBasis w))]

theorem hasDerivAt_tiltedDirectional_line (ρ : Operator) (t : ℝ)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) (v w : Coord) :
    HasDerivAt (fun s : ℝ => tiltedDirectional ρ t (q + s • w) v)
      (tiltedSecondDirectional ρ t q v w) 0 := by
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  let W := chartDirection pauliBasis w
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hT : (partialTranspose A).PosDef := positiveDefinite_iff_matrix.mp hq.2
  have h₁ : HasDerivAt (fun s : ℝ => (dLog (A + s • W) V).trace.re)
      (dLogMixedMatrix A V W).trace.re 0 := by
    simpa only [one_mul] using hasDerivAt_trace_dLog_mixed hA (1 : Operator) V W
  have h₂ : HasDerivAt (fun s : ℝ =>
      (dLog (partialTranspose A + s • partialTranspose W) (partialTranspose V)).trace.re)
      (dLogMixedMatrix (partialTranspose A) (partialTranspose V) (partialTranspose W)).trace.re 0 := by
    simpa only [one_mul] using hasDerivAt_trace_dLog_mixed hT
      (1 : Operator) (partialTranspose V) (partialTranspose W)
  have h₃ := hasDerivAt_trace_dLog_mixed hA ρ V W
  refine ((h₁.neg.sub h₂).sub (h₃.const_mul t)).congr_of_eventuallyEq ?_
  filter_upwards with s
  dsimp only [tiltedDirectional]
  rw [affineState_add_direction, partialTranspose_add_direction]
  rfl

theorem tiltedSecondDirectional_diagonal_pos {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {q v : Coord}
    (hq : q ∈ strictDomain pauliBasis) (hv : v ≠ 0) :
    0 < tiltedSecondDirectional ρ t q v v := by
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hT : (partialTranspose A).PosDef := positiveDefinite_iff_matrix.mp hq.2
  have hV : V.IsHermitian := chartDirection_isHermitian v
  have hTV : (partialTranspose V).IsHermitian :=
    hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian (hermitian_iff_matrix.mpr hV))
  have hp := traceLogCurvature_pos Matrix.PosDef.one hA hV (chartDirection_ne_zero hv)
  have hn₁ := traceLogCurvature_nonneg Matrix.PosSemidef.one hT hTV
  have hn₂ := mul_nonneg ht (traceLogCurvature_nonneg hρ hA hV)
  change 0 < -(dLogMixedMatrix A V V).trace.re -
    (dLogMixedMatrix (partialTranspose A) (partialTranspose V) (partialTranspose V)).trace.re -
    t * (ρ * dLogMixedMatrix A V V).trace.re
  rw [dLogMixedMatrix_diag, dLogMixedMatrix_diag]
  have h₁ := trace_dLogCurvature_eq_neg hA (1 : Operator) V
  have h₂ := trace_dLogCurvature_eq_neg hT (1 : Operator) (partialTranspose V)
  have h₃ := trace_dLogCurvature_eq_neg hA ρ V
  rw [one_mul] at h₁ h₂
  rw [h₁, h₂, h₃]
  linarith

end Vienna08
