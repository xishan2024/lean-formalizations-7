module
public import Vienna08.LowRankPairedCoercivity
public import Vienna08.TiltedFullRankTail

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology ComplexOrder

namespace Vienna08
set_option maxRecDepth 2500
set_option maxHeartbeats 700000

theorem lowRank_traceLogCurvature_on_compact {ρ : Operator} (hρ : ρ.PosSemidef)
    {K : Set Coord} (hK : IsCompact K) (hPPT : K ⊆ pptPauliDomain)
    (hspan : ∀ q ∈ K, ∀ u ∈ Icc (1/4 : ℝ) (3/8),
      3 ≤ (Matrix.fromCols (lowRankResolvent q u * ρ)
        (lowRankResolvent q (u+1/4) * ρ)).rank) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ q ∈ K, q ∈ strictDomain pauliBasis → ∀ v : Coord,
      μ * ‖v‖^2 ≤ traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) := by
  obtain ⟨c,hc,H⟩ := lowRankPairedKernel_uniform hρ hK hPPT hspan
  refine ⟨c/8,by positivity,?_⟩
  have hn (q : Coord) (hqK : q ∈ K) (hq : q ∈ strictDomain pauliBasis) (v : Coord) (hv : ‖v‖ = 1) :
      c/8 ≤ traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) := by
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

    have hsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
        IntervalIntegrable k volume a b := hI.mono_set (by
          rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc ha hb)
    have h₁ := hsub (a := 1/4) (b := 3/8) (by norm_num) (by norm_num) (by norm_num)
    have h₂ := hsub (a := 1/2) (b := 5/8) (by norm_num) (by norm_num) (by norm_num)
    have hshift : IntervalIntegrable (fun u => k (u+1/4)) volume (1/4 : ℝ) (3/8) := by
      apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      exact hK.comp (continuous_id.add continuous_const).continuousOn
        (fun u hu => ⟨by linarith [hu.1],by linarith [hu.2]⟩)
    have Hpair := intervalIntegral.integral_mono_on (by norm_num : (1/4 : ℝ) ≤ 3/8)
      (intervalIntegrable_const (c := c)) (h₁.add hshift)
      (fun u hu => H q hqK v hv u hu)
    have he : (∫ _ in (1/4 : ℝ)..(3/8), c) = c/8 := by
      rw [intervalIntegral.integral_const]
      ring
    rw [he,intervalIntegral.integral_add h₁ hshift,intervalIntegral.integral_comp_add_right] at Hpair
    norm_num at Hpair
    have hmid := hsub (a := 3/8) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have hmid0 : 0 ≤ ∫ u in (3/8 : ℝ)..(1/2), k u :=
      intervalIntegral.integral_nonneg (by norm_num)
        (fun u hu => hnon u ⟨by linarith [hu.1],by linarith [hu.2]⟩)
    have hjoin := (intervalIntegral.integral_add_adjacent_intervals h₁ hmid).trans
      (Eq.refl _)
    have hjoin' := intervalIntegral.integral_add_adjacent_intervals (h₁.trans hmid) h₂
    have hn' : (∫ u in (1/4 : ℝ)..(5/8), k u) ≤ ∫ u in (0 : ℝ)..1, k u :=
      intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hnon u ⟨hu.1.le,hu.2⟩) hI
    change c/8 ≤ ∫ u in (0 : ℝ)..1, k u
    linarith only [Hpair,hmid0,hjoin,hjoin',hn']
  intro q hqK hq v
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
  have h := hn q hqK hq w hw
  have hs : traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) =
      (‖v‖*‖v‖) * traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis w) := by
    conv_lhs => rw [← he, chartDirection_smul_real, traceLogCurvature_direction_smul]
  rw [hs, pow_two, mul_comm (c/8)]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hp.le)


theorem lowRank_tiltedHessian_on_compact {ρ : Operator} (hρ : ρ.PosSemidef)
    {K : Set Coord} (hK : IsCompact K) (hPPT : K ⊆ pptPauliDomain)
    (hspan : ∀ q ∈ K, ∀ u ∈ Icc (1/4 : ℝ) (3/8),
      3 ≤ (Matrix.fromCols (lowRankResolvent q u * ρ)
        (lowRankResolvent q (u+1/4) * ρ)).rank) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ t : ℝ, 0 ≤ t → ∀ q ∈ K,
      q ∈ strictDomain pauliBasis → ∀ v : Coord,
      μ * t * ‖v‖^2 ≤ dot (tiltedHessianCLM ρ t q v) v := by
  obtain ⟨μ,hμ,H⟩ := lowRank_traceLogCurvature_on_compact hρ hK hPPT hspan
  refine ⟨μ,hμ,?_⟩
  intro t ht q hqK hq v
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
  have hcurv := mul_le_mul_of_nonneg_left (H q hqK hq v) ht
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
