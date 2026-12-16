module

public import Vienna08.TiltedOriginVelocity

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology BigOperators ComplexOrder

namespace Vienna08
set_option maxHeartbeats 650000

theorem trace_dLog_nonneg {A C : Operator} (hA : A.PosDef) (hC : C.PosSemidef) :
    0 ≤ (dLog A C).trace.re := by
  classical
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ (∫ u in (0 : ℝ)..1,
    ((logSegment A u)⁻¹ * C * (logSegment A u)⁻¹) i i).re
  change 0 ≤ Complex.reCLM (∫ u in (0 : ℝ)..1,
    ((logSegment A u)⁻¹ * C * (logSegment A u)⁻¹) i i)
  rw [← Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_dLogKernel hA C i i)]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u hu
  let R := (logSegment A u)⁻¹
  have hR : R.IsHermitian := (logSegment_posDef hA hu).inv.isHermitian
  have hp : (R * C * R).PosSemidef := by
    simpa only [hR.eq, Matrix.mul_assoc] using hC.conjTranspose_mul_mul_same R
  exact (Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))).1

theorem dLog_sub_direction {A : Operator} (hA : A.PosDef) (V W : Operator) :
    dLog A (V - W) = dLog A V - dLog A W := by
  rw [sub_eq_add_neg, dLog_add_direction hA, ← neg_one_smul ℝ W,
    dLog_smul_direction, neg_one_smul, sub_eq_add_neg]

theorem trace_dLog_self {A : Operator} (hA : A.PosDef) :
    (dLog A A).trace.re = 4 := by
  have hne : A.det.re ≠ 0 := (Complex.pos_iff.mp hA.det_pos).1.ne'
  have he (s : ℝ) (hs : 0 < 1+s) :
      -logDet (A + s • A) = -(4 * Real.log (1+s) + logDet A) := by
    rw [show A + s • A = (1+s) • A by rw [add_smul, one_smul]]
    unfold logDet
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.det_smul]
    change -Real.log (((((1+s : ℝ) : ℂ))^4 * A.det).re) = _
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [Real.log_mul (pow_ne_zero _ hs.ne') hne, Real.log_pow]
    norm_num
  have hpos : ∀ᶠ s : ℝ in 𝓝 0, 0 < 1+s := by
    have hc : Continuous (fun s : ℝ => 1+s) := continuous_const.add continuous_id
    exact hc.continuousAt.tendsto.eventually (eventually_gt_nhds (by norm_num))
  have hline : ∀ᶠ s : ℝ in 𝓝 0, (A + s • A).PosDef := hpos.mono fun s hs => by
    rw [show A+s • A = (1+s) • A by rw [add_smul, one_smul]]
    exact hA.smul hs
  have hd' : HasDerivAt (fun s : ℝ => 1+s) 1 0 := (hasDerivAt_id 0).const_add 1
  have hdlog : HasDerivAt (fun s : ℝ => Real.log (1+s)) 1 0 := by
    exact (hd'.log (by norm_num)).congr_deriv (by norm_num)
  have hd := ((hdlog.const_mul 4).add_const (logDet A)).neg
  have hD : HasDerivAt (fun s : ℝ => -logDet (A+s • A)) (-(4*1)) 0 :=
    hd.congr_of_eventuallyEq (hpos.mono he)
  have hn := (hasDerivAt_negLogDet_line hA hline).deriv.symm.trans hD.deriv
  linarith


theorem trace_dLog_comparison_bound {A C : Operator} (hA : A.PosDef) (hC : C.PosSemidef) :
    - (dLog A (C-A)).trace.re ≤ 4 := by
  have h := trace_dLog_nonneg hA hC
  rw [dLog_sub_direction hA, Matrix.trace_sub, Complex.sub_re, trace_dLog_self hA]
  linarith

theorem entropyObjective_support_positive {ρ : Operator} (hρ : ρ.PosSemidef)
    {q r : Coord} (hq : q ∈ strictDomain pauliBasis) (hr : r ∈ strictDomain pauliBasis) :
    -(ρ * dLog (affineState pauliBasis q)
      (affineState pauliBasis r - affineState pauliBasis q)).trace.re ≤
      entropyObjective ρ r - entropyObjective ρ q := by
  let P : ℝ →ᵃ[ℝ] Coord := AffineMap.lineMap q r
  let F := entropyObjective ρ ∘ P
  have hC : ConvexOn ℝ (P ⁻¹' strictDomain pauliBasis) F :=
    (entropyObjective_convex hρ).comp_affineMap P
  have h0 : (0 : ℝ) ∈ P ⁻¹' strictDomain pauliBasis := by
    simpa only [mem_preimage, P, AffineMap.lineMap_apply_zero] using hq
  have h1 : (1 : ℝ) ∈ P ⁻¹' strictDomain pauliBasis := by
    simpa only [mem_preimage, P, AffineMap.lineMap_apply_one] using hr
  have hD : HasDerivAt F
      (-(ρ * dLog (affineState pauliBasis q)
        (affineState pauliBasis r - affineState pauliBasis q)).trace.re) 0 := by
    apply (hasDerivAt_traceLog (positiveDefinite_iff_matrix.mp hq.1) ρ
      (affineState pauliBasis r - affineState pauliBasis q)).neg.congr_of_eventuallyEq
    filter_upwards with s
    change -traceLog ρ (affineState pauliBasis (P s)) = -traceLog ρ
      (affineState pauliBasis q + s • (affineState pauliBasis r - affineState pauliBasis q))
    dsimp only [P]
    rw [AffineMap.lineMap_apply_module]
    exact congrArg (fun M => -traceLog ρ M) (affineState_coordinateSegment pauliBasis q r s)
  simpa [slope_def_field, F, P] using hC.le_slope_of_hasDerivAt h0 h1 zero_lt_one hD


theorem tiltedObjective_gap_to_strict {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 < t) {y q r : Coord}
    (hq : q ∈ strictDomain pauliBasis) (hr : r ∈ strictDomain pauliBasis)
    (hmin : IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) q) :
    t * (entropyObjective ρ q - entropyObjective ρ r) ≤ 8 + 16 * ∑ i, |y i| := by
  let A := affineState pauliBasis q
  let C := affineState pauliBasis r
  let v := r-q
  have hAC : chartDirection pauliBasis v = C-A := by
    have hm := affineState_add_direction pauliBasis q v 1
    have hv : q + (1 : ℝ) • v = r := by simp [v, add_comm q]
    rw [hv, one_smul] at hm
    change chartDirection pauliBasis v = affineState pauliBasis r - affineState pauliBasis q
    rw [hm, add_sub_cancel_left]
  have hPT : partialTranspose (chartDirection pauliBasis v) =
      partialTranspose C - partialTranspose A := by
    rw [hAC]
    rfl
  have hA := positiveDefinite_iff_matrix.mp hq.1
  have hAp := positiveDefinite_iff_matrix.mp hq.2
  have hC := (positiveDefinite_iff_matrix.mp hr.1).posSemidef
  have hCp := (positiveDefinite_iff_matrix.mp hr.2).posSemidef
  have hb := trace_dLog_comparison_bound hA hC
  have hb' := trace_dLog_comparison_bound hAp hCp
  have hs := tiltedObjective_stationary hq hmin v
  change -(dLog A (chartDirection pauliBasis v)).trace.re -
      (dLog (partialTranspose A) (partialTranspose (chartDirection pauliBasis v))).trace.re -
      t*(ρ*dLog A (chartDirection pauliBasis v)).trace.re = dot y v at hs
  rw [hPT, hAC] at hs
  have hf := mul_le_mul_of_nonneg_left (entropyObjective_support_positive hρ hq hr) ht.le
  have hd : -dot y v ≤ 16 * ∑ i, |y i| := by
    unfold dot
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hv : |v i| ≤ 16 := by
      change |r i - q i| ≤ 16
      have ha := abs_sub (r i) (q i)
      linarith [strictDomain_coordinate_bound hr i,strictDomain_coordinate_bound hq i]
    calc
      -(y i * v i) ≤ |y i * v i| := neg_le_abs _
      _ = |y i| * |v i| := abs_mul _ _
      _ ≤ |y i| * 16 := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ = 16 * |y i| := mul_comm _ _
  change t * (-(ρ * dLog A (C-A)).trace.re) ≤
    t*(entropyObjective ρ r - entropyObjective ρ q) at hf
  change -(dLog A (C-A)).trace.re ≤ 4 at hb
  change -(dLog (partialTranspose A) (partialTranspose C-partialTranspose A)).trace.re ≤ 4 at hb'
  linarith

theorem inverseTiltedPath_gap_to_strict {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 < t) (y : Coord) {r : Coord} (hr : r ∈ strictDomain pauliBasis) :
    entropyObjective ρ (inverseTiltedPath hρ y t) - entropyObjective ρ r ≤
      (8 + 16 * ∑ i, |y i|) / t := by
  have h := inverseTiltedPath_min hρ y t ht.le
  exact (le_div_iff₀ ht).2 (by
    rw [mul_comm]
    exact tiltedObjective_gap_to_strict hρ ht h.1 hr h.2)


theorem inverseTiltedPath_gap_uniform {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ pptPauliDomain) {L : ℝ}
    (hL : extendedEntropyObjective ρ q = (L : EReal))
    {t : ℝ} (ht : 0 < t) {y : Coord} (hy : y ∈ initialTiltBall) :
    entropyObjective ρ (inverseTiltedPath hρ y t) - L ≤ 248 / t := by
  have hi (i : Fin 15) : |y i| ≤ 1 := by
    have hb : ∑ j, y j * y j ≤ 1 := hy
    have hle : y i * y i ≤ ∑ j, y j * y j :=
      Finset.single_le_sum (f := fun j => y j * y j)
        (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
    have hs : |y i| * |y i| ≤ 1 := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (y i))]
      exact hle.trans hb
    nlinarith [abs_nonneg (y i)]
  have hs : (∑ i, |y i|) ≤ 15 :=
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i).trans_eq (by simp)
  let f := entropyObjective ρ (inverseTiltedPath hρ y t)
  change f - L ≤ 248 / t
  by_contra! hn
  obtain ⟨r,hr,hlt⟩ := strict_approximant_of_finite_extended hρ hq hL
    (u := f - 248/t) (by linarith)
  have hgap := inverseTiltedPath_gap_to_strict hρ ht y hr
  have hC : (8 + 16 * ∑ i, |y i|) / t ≤ 248 / t :=
    div_le_div_of_nonneg_right (by linarith) ht.le
  have h := hgap.trans hC
  change f - entropyObjective ρ r ≤ 248 / t at h
  linarith


theorem inverseTiltedPath_gap_nonneg {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} {L : ℝ} (hL : extendedEntropyObjective ρ q = (L : EReal))
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q)
    {t : ℝ} (ht : 0 ≤ t) (y : Coord) :
    0 ≤ entropyObjective ρ (inverseTiltedPath hρ y t) - L := by
  have hs := (inverseTiltedPath_min hρ y t ht).1
  have hh : inverseTiltedPath hρ y t ∈ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure hs
  have h := hmin hh
  change extendedEntropyObjective ρ q ≤ extendedEntropyObjective ρ (inverseTiltedPath hρ y t) at h
  rw [hL, extendedEntropyObjective_strict hρ hs.1] at h
  exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp h)

end Vienna08
