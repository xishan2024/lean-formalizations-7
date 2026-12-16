module

public import Vienna08.TiltedGap
public import Vienna08.RankThreeCurvature

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology BigOperators ComplexOrder Matrix.Norms.Operator

namespace Vienna08
set_option maxHeartbeats 800000

noncomputable def entropyCurvatureKernel (ρ : Operator) (z : (Coord × Coord) × ℝ) : ℝ :=
  let R := (logSegment (affineState pauliBasis z.1.1) z.2)⁻¹
  let V := chartDirection pauliBasis z.1.2
  (2*z.2) * (ρ * (R * V * R * V * R)).trace.re

theorem continuous_chartDirection : Continuous (chartDirection pauliBasis) := by
  apply continuous_matrix
  intro i j
  unfold chartDirection
  exact continuous_finsetSum _ fun k _ =>
    (Complex.continuous_ofReal.comp (continuous_apply k)).mul continuous_const

noncomputable def curvatureCore (ρ : Operator) (z : Operator × Operator) : ℝ :=
  (ρ * (z.1 * z.2 * z.1 * z.2 * z.1)).trace.re

theorem continuous_curvatureCore (ρ : Operator) : Continuous (curvatureCore ρ) := by
  have hR : Continuous (Prod.fst : Operator × Operator → Operator) := continuous_fst
  have hV : Continuous (Prod.snd : Operator × Operator → Operator) := continuous_snd
  have hM : Continuous (fun z : Operator × Operator =>
      ρ * (z.1 * z.2 * z.1 * z.2 * z.1)) :=
    continuous_const.mul ((((hR.mul hV).mul hR).mul hV).mul hR)
  have htr : Continuous (fun M : Operator => M.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact htr.comp hM

theorem continuousAt_entropyCurvatureKernel (ρ : Operator) {q v : Coord} {u : ℝ}
    (hR : IsUnit (logSegment (affineState pauliBasis q) u)) :
    ContinuousAt (entropyCurvatureKernel ρ) ((q,v),u) := by
  let z : (Coord × Coord) × ℝ := ((q,v),u)
  let S : (Coord × Coord) × ℝ → Operator :=
    fun x => logSegment (affineState pauliBasis x.1.1) x.2
  let R : (Coord × Coord) × ℝ → Operator := fun x => (S x)⁻¹
  let V : (Coord × Coord) × ℝ → Operator := fun x => chartDirection pauliBasis x.1.2
  have hAff : Continuous (affineState pauliBasis) :=
    continuous_matrix (continuous_affineState_entry pauliBasis)
  have hS : Continuous S := by
    change Continuous (fun x : (Coord × Coord) × ℝ =>
      logSegment (affineState pauliBasis x.1.1) x.2)
    unfold logSegment
    exact ((continuous_const.sub continuous_snd).smul continuous_const).add
      (continuous_snd.smul (hAff.comp (continuous_fst.comp continuous_fst)))
  have hdet : (S z).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (S z)).mp hR).ne_zero
  have hinv : ContinuousAt Ring.inverse (S z).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hRI : ContinuousAt (fun A : Operator => A⁻¹) (S z) := continuousAt_matrix_inv _ hinv
  have hR' : ContinuousAt R z := hRI.comp (f := S) hS.continuousAt
  have hV : ContinuousAt V z :=
    (continuous_chartDirection.comp (continuous_snd.comp continuous_fst)).continuousAt
  have hc : ContinuousAt (fun x => curvatureCore ρ (R x,V x)) z :=
    (continuous_curvatureCore ρ).continuousAt.comp (hR'.prodMk hV)
  have ht : ContinuousAt (fun x : (Coord × Coord) × ℝ => 2*x.2) z :=
    continuousAt_const.mul continuous_snd.continuousAt
  exact ht.mul hc

theorem chartDirection_trace_zero (v : Coord) :
    (chartDirection pauliBasis v).trace = 0 := by
  change (∑ i : Basis, ∑ k : Fin 15, (v k : ℂ) * pauliBasis k i i) = 0
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, pauliBasis_trace, mul_zero, Finset.sum_const_zero]

theorem entropyCurvatureKernel_uniform_pos {ρ : Operator} (hρ : ρ.PosSemidef) (hrank : 3 ≤ ρ.rank) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ pptPauliDomain, ∀ v : Coord, ‖v‖ = 1 →
      ∀ u ∈ Icc (1/4 : ℝ) (1/2), c ≤ entropyCurvatureKernel ρ ((q,v),u) := by
  let K := (pptPauliDomain ×ˢ Metric.sphere (0 : Coord) 1) ×ˢ Icc (1/4 : ℝ) (1/2)
  have hc : IsCompact K :=
    (pptPauliDomain_compact.prod (isCompact_sphere _ _)).prod isCompact_Icc
  have hp (z : (Coord × Coord) × ℝ) (hz : z ∈ K) :
      (logSegment (affineState pauliBasis z.1.1) z.2).PosDef := by
    exact logSegment_posDef_psd (positiveSemidefinite_iff_matrix.mp hz.1.1.1.1)
      (by linarith [hz.2.1]) (by linarith [hz.2.2])
  have hh : ContinuousOn (entropyCurvatureKernel ρ) K :=
    fun z hz => (continuousAt_entropyCurvatureKernel ρ (hp z hz).isUnit).continuousWithinAt
  by_cases he : K.Nonempty
  · obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn he hh
    refine ⟨entropyCurvatureKernel ρ z,?_,?_⟩
    · have hn : ‖z.1.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz.1.2
      have hne : z.1.2 ≠ 0 := by intro hh'; simp [hh'] at hn
      have hv := chartDirection_ne_zero hne
      exact mul_pos (by linarith [hz.2.1])
        (trace_resolventHessian_pos_rank_three hρ hrank (hp z hz).inv (chartDirection_isHermitian _) (chartDirection_trace_zero _) hv)
    · intro q hq v hv u hu
      exact hm (show ((q,v),u) ∈ K from ⟨⟨hq,by simpa [Metric.mem_sphere, dist_zero_right] using hv⟩,hu⟩)
  · refine ⟨1,zero_lt_one,?_⟩
    intro q hq v hv u hu
    exact (he ⟨((q,v),u),⟨⟨hq,by simpa [Metric.mem_sphere, dist_zero_right] using hv⟩,hu⟩⟩).elim


theorem traceLogCurvature_direction_smul (ρ A V : Operator) (c : ℝ) :
    traceLogCurvature ρ A (c • V) = (c*c)*traceLogCurvature ρ A V := by
  unfold traceLogCurvature
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul]
  ring

theorem traceLogCurvature_uniform_coercive {ρ : Operator} (hρ : ρ.PosSemidef) (hrank : 3 ≤ ρ.rank) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ q ∈ strictDomain pauliBasis, ∀ v : Coord,
      μ * ‖v‖^2 ≤ traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) := by
  obtain ⟨c,hc,H⟩ := entropyCurvatureKernel_uniform_pos hρ hrank
  refine ⟨c/4,by positivity,?_⟩
  have hn (q : Coord) (hq : q ∈ strictDomain pauliBasis) (v : Coord) (hv : ‖v‖ = 1) :
      c/4 ≤ traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) := by
    have hq' : q ∈ pptPauliDomain := by
      rw [← closure_strictPauliDomain]
      exact subset_closure hq
    let k := fun u : ℝ => entropyCurvatureKernel ρ ((q,v),u)
    have hA := positiveDefinite_iff_matrix.mp hq.1
    have hK : ContinuousOn k (Icc 0 1) := by
      intro u hu
      have hp := (logSegment_posDef hA hu).isUnit
      have hp' : Continuous (fun x : ℝ => ((q,v),x)) := continuous_const.prodMk continuous_id
      exact ((continuousAt_entropyCurvatureKernel ρ hp).comp hp'.continuousAt).continuousWithinAt
    have hI : IntervalIntegrable k volume 0 1 := by
      apply hK.intervalIntegrable_of_Icc
      norm_num
    have hnon (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ k u := by
      let R := (logSegment (affineState pauliBasis q) u)⁻¹
      let V := chartDirection pauliBasis v
      have hp := trace_mul_psd_nonneg hρ
        (resolventHessian_psd (logSegment_posDef hA hu).inv.posSemidef (chartDirection_isHermitian v))
      exact mul_nonneg (by linarith [hu.1]) (Complex.nonneg_iff.mp hp).1
    have hle : (∫ u in (1/4 : ℝ)..(1/2), k u) ≤ ∫ u in (0 : ℝ)..1, k u :=
      intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hnon u ⟨hu.1.le,hu.2⟩) hI
    have hsub : IntervalIntegrable k volume (1/4 : ℝ) (1/2) :=
      hI.mono_set (by
        rw [uIcc_of_le (by norm_num : (1/4 : ℝ) ≤ 1/2),uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Icc_subset_Icc (by norm_num) (by norm_num))
    have hc' : (∫ _ in (1/4 : ℝ)..(1/2), c) ≤ ∫ u in (1/4 : ℝ)..(1/2), k u :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hsub
        (fun u hu => H q hq' v hv u hu)
    have he : (∫ _ in (1/4 : ℝ)..(1/2), c) = c/4 := by
      rw [intervalIntegral.integral_const]
      ring
    rw [he] at hc'
    exact hc'.trans hle
  intro q hq v
  by_cases hv : v = 0
  · simp only [hv, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact traceLogCurvature_nonneg hρ (positiveDefinite_iff_matrix.mp hq.1)
      (chartDirection_isHermitian _)
  let w := ‖v‖⁻¹ • v
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have he : ‖v‖ • w = v := by
    simp only [w, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have h := hn q hq w hw
  have hs : traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) =
      (‖v‖*‖v‖) * traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis w) := by
    conv_lhs => rw [← he, chartDirection_smul_real, traceLogCurvature_direction_smul]
  rw [hs, pow_two, mul_comm (c/4)]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hp.le)


theorem tiltedHessian_uniform_coercive {ρ : Operator} (hρ : ρ.PosSemidef) (hrank : 3 ≤ ρ.rank) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ t : ℝ, 0 ≤ t → ∀ q ∈ strictDomain pauliBasis, ∀ v : Coord,
      μ * t * ‖v‖^2 ≤ dot (tiltedHessianCLM ρ t q v) v := by
  obtain ⟨μ,hμ,H⟩ := traceLogCurvature_uniform_coercive hρ hrank
  refine ⟨μ,hμ,?_⟩
  intro t ht q hq v
  rw [coe_tiltedHessianCLM ρ t hq, ← tiltedSecondDirectional_eq_dot_hessian ρ t hq]
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hT : (partialTranspose A).PosDef := positiveDefinite_iff_matrix.mp hq.2
  have hV : V.IsHermitian := chartDirection_isHermitian v
  have hTV : (partialTranspose V).IsHermitian :=
    hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian (hermitian_iff_matrix.mpr hV))
  have hbar₁ := traceLogCurvature_nonneg Matrix.PosSemidef.one hA hV
  have hbar₂ := traceLogCurvature_nonneg Matrix.PosSemidef.one hT hTV
  have hcurv := mul_le_mul_of_nonneg_left (H q hq v) ht
  change _ ≤ -(dLogMixedMatrix A V V).trace.re -
    (dLogMixedMatrix (partialTranspose A) (partialTranspose V) (partialTranspose V)).trace.re -
    t * (ρ * dLogMixedMatrix A V V).trace.re
  rw [dLogMixedMatrix_diag, dLogMixedMatrix_diag]
  have h₁ := trace_dLogCurvature_eq_neg hA (1 : Operator) V
  have h₂ := trace_dLogCurvature_eq_neg hT (1 : Operator) (partialTranspose V)
  rw [one_mul] at h₁ h₂
  rw [h₁, h₂, trace_dLogCurvature_eq_neg hA]
  change t * (μ * ‖v‖^2) ≤ t * traceLogCurvature ρ A V at hcurv
  linarith [show μ*t*‖v‖^2 = t*(μ*‖v‖^2) by ring]

end Vienna08
