module
public import Vienna08.LowRankSchmidtPair
public import Vienna08.LowRankFlatPPTCompact

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped ComplexOrder Topology
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem lowRank_tilted_combined_of_test_leakage {ρ : Operator} {q : Coord}
    (hq : q ∈ strictDomain pauliBasis) {t C : ℝ} (ht : 0 < t) (hC : 0 < C)
    (B : Operator) (hB : B.PosSemidef)
    (hLeak : (B * affineState pauliBasis q).trace.re ≤ C/t) (v : Coord) :
    let A := affineState pauliBasis q
    let V := chartDirection pauliBasis v
    (t * (B * V).trace.re / C)^2 + t * traceLogCurvature ρ A V ≤
      dot (tiltedHessianCLM ρ t q v) v := by
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  change (t * (B * V).trace.re / C)^2 + t * traceLogCurvature ρ A V ≤
    dot (tiltedHessianCLM ρ t q v) v
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hT : (partialTranspose A).PosDef := positiveDefinite_iff_matrix.mp hq.2
  have hV : V.IsHermitian := chartDirection_isHermitian v
  have hTV : (partialTranspose V).IsHermitian :=
    hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian (hermitian_iff_matrix.mpr hV))
  have hnonneg := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hB hA.posSemidef)).1
  have hl : t * (B * A).trace.re ≤ C := by
    linarith only [(le_div_iff₀ ht).mp hLeak]
  have hb := lowRank_supportVector_barrier hA hV hB
  have hb₀ := traceLogCurvature_nonneg Matrix.PosSemidef.one hA hV
  have hsq₁ := mul_le_mul_of_nonneg_left hb (sq_nonneg (t/C))
  have hsq₂ : (t/C * ((B * A).trace).re)^2 ≤ 1 := by
    have h01 : t/C * ((B * A).trace).re ≤ 1 := by
      calc
        _ = (t * ((B * A).trace).re) / C := by ring
        _ ≤ 1 := (div_le_iff₀ hC).2 (by simpa only [one_mul] using hl)
    have h00 := mul_nonneg (div_nonneg ht.le hC.le) hnonneg
    nlinarith only [mul_nonneg h00 (sub_nonneg.mpr h01), h01]
  have hbar : (t * (B * V).trace.re / C)^2 ≤ traceLogCurvature 1 A V := by
    calc
      _ ≤ (t/C * ((B * A).trace).re)^2 * traceLogCurvature 1 A V := by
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


theorem lowRank_exists_small_pair_kernel {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) (v : Coord) :
    ∃ u ∈ Icc (1/4 : ℝ) (3/8), lowRankPairedKernel ρ ((q,v),u) ≤
      16 * traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) := by
  let k := fun u : ℝ => entropyCurvatureKernel ρ ((q,v),u)
  have hA := positiveDefinite_iff_matrix.mp hq.1
  have hK : ContinuousOn k (Icc 0 1) := by
    intro u hu
    have hp := (logSegment_posDef hA hu).isUnit
    have hp' : Continuous (fun x : ℝ => ((q,v),x)) := continuous_const.prodMk continuous_id
    exact ((continuousAt_entropyCurvatureKernel ρ hp).comp hp'.continuousAt).continuousWithinAt
  have hI : IntervalIntegrable k volume 0 1 :=
    hK.intervalIntegrable_of_Icc (by norm_num)
  have hnon (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ k u := by
    have h := trace_mul_psd_nonneg hρ
      (resolventHessian_psd (logSegment_posDef hA hu).inv.posSemidef (chartDirection_isHermitian v))
    exact mul_nonneg (by linarith [hu.1]) (Complex.nonneg_iff.mp h).1
  have hsub : Icc (1/4 : ℝ) (3/8) ⊆ Icc 0 1 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hshift : ContinuousOn (fun u : ℝ => k (u+1/4)) (Icc (1/4) (3/8)) := by
    exact hK.comp (continuous_id.add continuous_const).continuousOn
      (fun _ hu => ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (1/4:ℝ) ≤ 3/8)) ((hK.mono hsub).add hshift)
  have hwin : IntervalIntegrable k volume (1/4) (3/8) :=
    (hK.mono hsub).intervalIntegrable_of_Icc (by norm_num)
  have hwin' : IntervalIntegrable (fun u : ℝ => k (u+1/4)) volume (1/4) (3/8) :=
    hshift.intervalIntegrable_of_Icc (by norm_num : (1/4:ℝ) ≤ 3/8)
  have hb := intervalIntegral.integral_mono_on (by norm_num : (1/4:ℝ) ≤ 3/8)
    (intervalIntegrable_const (c := k u + k (u+1/4))) (hwin.add hwin') (fun x hx => hm hx)
  have hgo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      (∫ u in a..b, k u) ≤ ∫ u in (0:ℝ)..1, k u :=
    intervalIntegral.integral_mono_interval ha hab hb
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hnon u ⟨hu.1.le,hu.2⟩) hI
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hwin hwin',
    intervalIntegral.integral_comp_add_right] at hb
  norm_num at hb
  refine ⟨u,hu,?_⟩
  change k u + k (u+1/4) ≤ 16 * ∫ u in (0:ℝ)..1, k u
  linarith only [hb, hgo (a := 1/4) (b := 3/8) (by norm_num) (by norm_num) (by norm_num),
    hgo (a := 1/2) (b := 5/8) (by norm_num) (by norm_num) (by norm_num)]

#print axioms lowRank_tilted_combined_of_test_leakage
#print axioms lowRank_exists_small_pair_kernel
end Vienna08
