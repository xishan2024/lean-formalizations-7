module
public import Vienna08.LowRankPPTLogGap

@[expose] public section
open Matrix Set Filter
open scoped ComplexOrder MatrixOrder Topology
namespace Vienna08

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
theorem lowRank_support_nondegenerate {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ pptPauliDomain) {v : Coord} (hv : v ≠ 0)
    {u : ℝ} (hu : u ∈ Icc (1/4 : ℝ) (1/2))
    (hL : ((1-lowRankSupport hρ) * affineState pauliBasis q).trace.re = 0)
    (hE : entropyCurvatureKernel ρ ((q,v),u) = 0) :
    ∃ B : Operator, B.PosSemidef ∧ (1-lowRankSupport hρ-B).PosSemidef ∧
      0 < (B * chartDirection pauliBasis v).trace.re := by
  let P := lowRankSupport hρ
  obtain ⟨hP, hPP, D, hD⟩ := lowRank_support_projector_and_factor hρ
  change P.IsHermitian at hP
  change P * P = P at hPP
  change ρ * D = P at hD
  let Q : Operator := 1-P
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  let M := logSegment A u
  let R := M⁻¹
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hQQ : Q*Q=Q := by
    dsimp [Q]
    simp only [sub_mul, mul_sub, mul_one, one_mul, hPP]
    abel
  have hQpsd : Q.PosSemidef := by
    simpa only [hQ.eq,hQQ] using Matrix.posSemidef_conjTranspose_mul_self Q
  have hA := positiveSemidefinite_iff_matrix.mp hq.1.1
  have hQA : Q * A = 0 := lowRank_trace_psd_zero_mul hQpsd hA hL
  have hAH : A.IsHermitian := hA.isHermitian
  have hAQ : A * Q = 0 := by
    have H := congrArg Matrix.conjTranspose hQA
    simpa only [Matrix.conjTranspose_mul, hQ.eq, hAH.eq,
      Matrix.conjTranspose_zero] using H
  have hAP : A * P = A := by
    change A * (1-P) = 0 at hAQ
    rw [mul_sub, mul_one, sub_eq_zero] at hAQ
    exact hAQ.symm
  have hPA : P * A = A := by
    change (1-P) * A = 0 at hQA
    rw [sub_mul, one_mul, sub_eq_zero] at hQA
    exact hQA.symm
  have hM : M.PosDef := logSegment_posDef_psd hA (by linarith [hu.1]) (by linarith [hu.2])
  have hR : R.PosDef := hM.inv
  have hmR : M * R = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  have hRm : R * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  have hMP : M * P = P * M := by
    dsimp [M, logSegment]
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hAP,hPA]
  have hV : V.IsHermitian := chartDirection_isHermitian v
  have h0 : (ρ * (R * V * R * V * R)).trace.re = 0 := by
    change (2*u) * (ρ * (R * V * R * V * R)).trace.re = 0 at hE
    exact (mul_eq_zero.mp hE).resolve_left (by linarith [hu.1])
  have hann := resolventEnergy_zero_implies_annihilation hρ hR hV h0
  have hanP : V * R * P = 0 := by
    calc
      V * R * P = (V * R * ρ) * D := by rw [← hD]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hann, zero_mul]
  have hvP : V * P = 0 := calc
    _ = V * (R * M) * P := by rw [hRm, mul_one]
    _ = V * (R * (M * P)) := by simp only [Matrix.mul_assoc]
    _ = (V * R * P) * M := by rw [hMP]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hanP, zero_mul]
  have hPV : P * V = 0 := by
    have H := congrArg Matrix.conjTranspose hvP
    simpa only [Matrix.conjTranspose_mul, hV.eq, hP.eq, Matrix.conjTranspose_zero] using H
  exact lowRank_trace_psd_test_detect hQ hQQ hV
    (by change (1-P)*V = V; rw [sub_mul, one_mul, hPV, sub_zero]) (chartDirection_trace_zero v)
    (chartDirection_ne_zero hv)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem lowRank_PPT_combined_directional {ρ : Operator}
    (hPPT : isPPT ρ)
    (B : Operator) (hB : B.PosSemidef) (hQB : (1-lowRankSupport (positiveSemidefinite_iff_matrix.mp hPPT.1.1)-B).PosSemidef)
    (y : Coord) (hy : y ∈ initialTiltBall) {t : ℝ} (ht : 0 < t)
    (v : Coord) :
    let q := inverseTiltedPath (positiveSemidefinite_iff_matrix.mp hPPT.1.1) y t
    let A := affineState pauliBasis q
    let V := chartDirection pauliBasis v
    (t * (B * V).trace.re / 248)^2 + t * traceLogCurvature ρ A V ≤
      dot (tiltedHessianCLM ρ t q v) v := by
  let hρ := positiveSemidefinite_iff_matrix.mp hPPT.1.1
  let P := lowRankSupport hρ
  let q := inverseTiltedPath hρ y t
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  change (t * (B * V).trace.re / 248)^2 + t * traceLogCurvature ρ A V ≤
    dot (tiltedHessianCLM ρ t q v) v
  have hq := (inverseTiltedPath_min hρ y t ht.le).1
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hT : (partialTranspose A).PosDef := positiveDefinite_iff_matrix.mp hq.2
  have hV : V.IsHermitian := chartDirection_isHermitian v
  have hTV : (partialTranspose V).IsHermitian :=
    hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian (hermitian_iff_matrix.mpr hV))
  have hnonneg := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hB hA.posSemidef)).1
  have hleak := inverseTiltedPath_PPT_supportLeakage hPPT y hy ht
  change (((1-P) * A).trace).re ≤ 248/t at hleak
  have hBA : (B * A).trace.re ≤ (((1-P) * A).trace).re := by
    have hd := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hQB hA.posSemidef)).1
    rw [sub_mul, Matrix.trace_sub, Complex.sub_re] at hd
    linarith
  have hleakB := hBA.trans hleak
  have hl : t * ((B * A).trace).re ≤ 248 := by
    linarith only [(le_div_iff₀ ht).mp hleakB]
  have hb := lowRank_supportVector_barrier hA hV hB
  have hb₀ := traceLogCurvature_nonneg Matrix.PosSemidef.one hA hV
  have hsq₁ := mul_le_mul_of_nonneg_left hb (sq_nonneg (t/248))
  have hsq₂ : (t/248 * ((B * A).trace).re)^2 ≤ 1 := by
    have h01 : t/248 * ((B * A).trace).re ≤ 1 := by
      calc
        _ = (t * ((B * A).trace).re) / 248 := by ring
        _ ≤ 1 := by norm_num [div_le_iff₀, hl]
    have h00 := mul_nonneg (div_nonneg ht.le (by norm_num : (0:ℝ) ≤ 248)) hnonneg
    nlinarith only [mul_nonneg h00 (sub_nonneg.mpr h01), h01]
  have hbar : (t * (B * V).trace.re / 248)^2 ≤ traceLogCurvature 1 A V := by
    calc
      _ ≤ (t/248 * ((B * A).trace).re)^2 * traceLogCurvature 1 A V := by
        convert hsq₁ using 1 <;> ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hsq₂ hb₀
  rw [coe_tiltedHessianCLM ρ t hq, ← tiltedSecondDirectional_eq_dot_hessian ρ t hq]
  change _ ≤ -(dLogMixedMatrix A V V).trace.re -
    (dLogMixedMatrix (partialTranspose A) (partialTranspose V) (partialTranspose V)).trace.re -
    t * (ρ * dLogMixedMatrix A V V).trace.re
  rw [dLogMixedMatrix_diag, dLogMixedMatrix_diag]
  have h₁ := trace_dLogCurvature_eq_neg hA (1 : Operator) V
  have h₂ := trace_dLogCurvature_eq_neg hT (1 : Operator) (partialTranspose V)
  rw [one_mul] at h₁ h₂
  rw [h₁, h₂, trace_dLogCurvature_eq_neg hA]
  linarith only [hbar, traceLogCurvature_nonneg Matrix.PosSemidef.one hT hTV]

#print axioms lowRank_support_nondegenerate
#print axioms lowRank_PPT_combined_directional
end Vienna08
