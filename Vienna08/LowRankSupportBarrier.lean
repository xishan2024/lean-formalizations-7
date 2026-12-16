module
public import Vienna08.LowRankLogSupportGap

@[expose] public section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace Vienna08

theorem lowRank_trace_mul_psd_le {X Y : Operator} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (X * Y).trace.re ≤ X.trace.re * Y.trace.re := by
  let U := hY.isHermitian.eigenvectorUnitary
  let e := hY.isHermitian.eigenvalues
  let D : Operator := Matrix.diagonal (fun i => (e i : ℂ))
  let F := Unitary.conjStarAlgAut ℂ Operator U
  have hF : F D = Y := hY.isHermitian.spectral_theorem.symm
  have htr : Y.trace.re = ∑ i, e i := by
    rw [hY.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp [e]
  have hBound : (((Y.trace.re : ℝ) : ℂ) • (1 : Operator) - Y).PosSemidef := by
    rw [← hF, ← map_one F, ← map_smul F, ← map_sub F, Unitary.conjStarAlgAut_apply]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    rw [hF]
    have hEq : ((Y.trace.re : ℝ) : ℂ) • (1 : Operator) - D =
        Matrix.diagonal (fun i => ((Y.trace.re - e i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [D, Matrix.diagonal_apply, Matrix.one_apply, hij]
    rw [hEq, Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast (sub_nonneg.mpr (htr.symm ▸ Finset.single_le_sum
      (fun j _ => hY.eigenvalues_nonneg j) (Finset.mem_univ i)) : 0 ≤ Y.trace.re - e i)
  have hh := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hX hBound)).1
  rw [mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_smul] at hh
  simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hh
  linarith

open Filter
open scoped Topology

theorem lowRank_traceLogCurvature_one_identity (W : Operator) :
    traceLogCurvature 1 1 W = (W * W).trace.re := by
  have he (u : ℝ) : logSegment (1 : Operator) u = 1 := by
    unfold logSegment
    rw [← add_smul, sub_add_cancel, one_smul]
  have hinv : (1 : Operator)⁻¹ = 1 := Matrix.inv_eq_left_inv (by simp)
  simp_rw [traceLogCurvature, he, hinv, one_mul, mul_one, mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  norm_num [integral_id]
  ring

theorem lowRank_traceLogCurvature_congr (S W : Operator) (hS : S.PosDef)
    (_hW : W.IsHermitian)
    (hn : ∀ᶠ t : ℝ in 𝓝 0, ((1 : Operator) + t • W).PosDef) :
    traceLogCurvature 1 (S * S) (S * W * S) = (W * W).trace.re := by
  have H (T : Operator) (hT : T.PosDef) : (S * T * S).PosDef := by
    simpa only [hS.isHermitian.eq, Matrix.mul_assoc] using
      hT.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hS.isUnit)
  have hSS : (S * S).PosDef := by simpa using H 1 Matrix.PosDef.one
  have hline (t : ℝ) : S * S + t • (S * W * S) = S * (1 + t • W) * S := by
    simp [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hn₂ : ∀ᶠ t : ℝ in 𝓝 0, (S * S + t • (S * W * S)).PosDef :=
    hn.mono fun t ht => hline t ▸ H _ ht
  have hp (T : Operator) (hT : T.PosDef) : 0 < T.det.re := by
    have hb := Complex.pos_iff.mp hT.det_pos
    exact hb.1
  have hEq : (fun t : ℝ => -logDet (S * S + t • (S * W * S))) =ᶠ[𝓝 0]
      (fun t : ℝ => -logDet (1 + t • W) - 2 * logDet S) := by
    filter_upwards [hn] with t ht
    rw [hline]
    unfold logDet
    have hs := Complex.pos_iff.mp hS.det_pos
    have hs' := Complex.pos_iff.mp ht.det_pos
    rw [Matrix.det_mul, Matrix.det_mul]
    simp only [Complex.mul_re, Complex.mul_im, hs.2.symm, hs'.2.symm, mul_zero, zero_mul,
      add_zero, sub_zero]
    rw [Real.log_mul (mul_pos hs.1 hs'.1).ne' hs.1.ne', Real.log_mul hs.1.ne' hs'.1.ne']
    ring
  have hd : deriv (fun t : ℝ => -logDet (S * S + t • (S * W * S))) =ᶠ[𝓝 0]
      deriv (fun t : ℝ => -logDet (1 + t • W)) := by
    filter_upwards [eventually_eventually_nhds.mpr hEq] with t ht
    have he : (fun x : ℝ => -logDet (S * S + x • (S * W * S))) =ᶠ[𝓝 t] (fun x : ℝ => -logDet (1 + x • W) - 2 * logDet S) := ht
    rw [he.deriv_eq, deriv_sub_const]
  have h₁ := (hasDerivAt_deriv_negLogDet_line hSS hn₂).deriv
  have h₂ := (hasDerivAt_deriv_negLogDet_line Matrix.PosDef.one hn).deriv
  rw [hd.deriv_eq, h₂, lowRank_traceLogCurvature_one_identity] at h₁
  exact h₁.symm


theorem lowRank_supportWeighted_barrier_congr (S W Q : Operator) (hS : S.PosDef)
    (hW : W.IsHermitian) (hQ : Q.PosSemidef)
    (hn : ∀ᶠ t : ℝ in 𝓝 0, ((1 : Operator) + t • W).PosDef) :
    (Q * S * (W * W) * S).trace.re ≤
      (Q * (S * S)).trace.re * traceLogCurvature 1 (S * S) (S * W * S) := by
  have hp : (S * Q * S).PosSemidef := by
    simpa only [hS.isHermitian.eq, Matrix.mul_assoc] using
      hQ.conjTranspose_mul_mul_same S
  rw [lowRank_traceLogCurvature_congr S W hS hW hn]
  have h₁ := lowRank_trace_mul_psd_le hp
    (show (W * W).PosSemidef by simpa only [hW.eq] using
      Matrix.posSemidef_conjTranspose_mul_self W)
  rw [Matrix.mul_assoc S Q S, Matrix.trace_mul_comm S (Q * S)] at h₁
  rw [Matrix.trace_mul_comm (Q * S * (W * W)) S]
  simpa only [Matrix.mul_assoc] using h₁

#print axioms lowRank_supportWeighted_barrier_congr

theorem lowRank_trace_weighted_square {X W : Operator} (hX : X.PosSemidef)
    (hW : W.IsHermitian) :
    (X * W).trace.re ^ 2 ≤ X.trace.re * (X * (W * W)).trace.re := by
  let a := X.trace.re
  let b := (X * W).trace.re
  let c := (X * (W * W)).trace.re
  have ha : 0 ≤ a := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  rcases ha.eq_or_lt with ha | ha
  · have hz : X = 0 := hX.trace_eq_zero_iff.mp
      (Complex.ext ha.symm (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm)
    simp [hz]
  have H (r : ℝ) : 0 ≤ c - (2*r)*b + r*r*a := by
    let E : Operator := W - (r : ℂ) • 1
    have hE : E.IsHermitian := hW.sub (Matrix.isHermitian_one.smul (show IsSelfAdjoint (r : ℂ) by exact Complex.conj_ofReal r))
    have hP : (E * E).PosSemidef := by
      simpa only [hE.eq] using Matrix.posSemidef_conjTranspose_mul_self E
    have h := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hX hP)).1
    simp only [E, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
      mul_one, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero] at h
    dsimp [a,b,c]
    linarith
  have hh := H (b/a)
  have hh' := mul_nonneg ha.le hh
  change b ^ 2 ≤ a * c
  field_simp [ha.ne'] at hh'
  nlinarith

theorem lowRank_supportVector_barrier_congr (S W Q : Operator) (hS : S.PosDef)
    (hW : W.IsHermitian) (hQ : Q.PosSemidef)
    (hn : ∀ᶠ t : ℝ in 𝓝 0, ((1 : Operator) + t • W).PosDef) :
    (Q * (S * W * S)).trace.re ^ 2 ≤
      (Q * (S * S)).trace.re ^ 2 * traceLogCurvature 1 (S * S) (S * W * S) := by
  have hp : (S * Q * S).PosSemidef := by
    simpa only [hS.isHermitian.eq, Matrix.mul_assoc] using hQ.conjTranspose_mul_mul_same S
  have h := lowRank_trace_weighted_square hp hW
  have h₁ : (S * Q * S).trace = (Q * (S * S)).trace := by
    rw [Matrix.mul_assoc S Q S, Matrix.trace_mul_comm S (Q * S), Matrix.mul_assoc]
  have h₂ : (S * Q * S * W).trace = (Q * (S * W * S)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm S]
    simp only [Matrix.mul_assoc]
  have h₃ : (S * Q * S * (W * W)).trace = (Q * S * (W * W) * S).trace := by
    rw [Matrix.trace_mul_comm (Q * S * (W * W)) S]
    congr 1
    simp only [Matrix.mul_assoc]
  rw [h₁, h₂, h₃] at h
  have hpos := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  rw [h₁] at hpos
  have H := mul_le_mul_of_nonneg_left (lowRank_supportWeighted_barrier_congr S W Q hS hW hQ hn) hpos
  exact h.trans (by simpa only [pow_two, mul_assoc] using H)

#print axioms lowRank_supportVector_barrier_congr

theorem lowRank_supportVector_barrier {A V Q : Operator} (hA : A.PosDef)
    (hV : V.IsHermitian) (hQ : Q.PosSemidef) :
    (Q * V).trace.re ^ 2 ≤ (Q * A).trace.re ^ 2 * traceLogCurvature 1 A V := by
  let S := CFC.sqrt A
  have hS₀ : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSS : S * S = A := by
    simpa only [S, pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hS : S.PosDef := hS₀.posDef_iff_isUnit.mpr
    ((isUnit_mul_self_iff).mp (hSS.symm ▸ hA.isUnit))
  let Z := S⁻¹
  let W := Z * V * Z
  have hZ : Z.PosDef := hS.inv
  have hW : W.IsHermitian := by
    show (Z * V * Z).IsHermitian
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZ.isHermitian.eq,
      hV.eq, Matrix.mul_assoc]
  have hSd := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hW' : S * W * S = V := by
    have hSZ : S * Z = 1 := Matrix.mul_nonsing_inv S hSd
    have hZS : Z * S = 1 := Matrix.nonsing_inv_mul S hSd
    change S * (Z * V * Z) * S = V
    calc
      _ = (S * Z) * V * (Z * S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSZ, hZS, one_mul, mul_one]
  have ho : IsOpen {t : ℝ | positiveDefinite ((1 : Operator) + t • W)} := by
    apply isOpen_positiveDefinite_family
    · intro i j
      simp only [Matrix.add_apply, Matrix.smul_apply]
      fun_prop
    · intro t
      exact hermitian_iff_matrix.mpr
        (Matrix.isHermitian_one.add (hW.smul (IsSelfAdjoint.all t)))
  have h0 : (0 : ℝ) ∈ {t : ℝ | positiveDefinite ((1 : Operator) + t • W)} := by
    change positiveDefinite ((1 : Operator) + (0 : ℝ) • W)
    simpa only [zero_smul, add_zero] using
      positiveDefinite_iff_matrix.mpr (Matrix.PosDef.one : (1 : Operator).PosDef)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ((1 : Operator) + t • W).PosDef :=
    by
      have hpp : ∀ᶠ t : ℝ in 𝓝 0, positiveDefinite ((1 : Operator) + t • W) := ho.mem_nhds h0
      exact hpp.mono fun _ ht => positiveDefinite_iff_matrix.mp ht
  simpa only [hSS, hW'] using lowRank_supportVector_barrier_congr S W Q hS hW hQ hn

#print axioms lowRank_supportVector_barrier

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Along flat-spectrum PPT optimizer paths, the full Hessian jointly controls
the entropy curvature and every PSD test in the complementary support.
The latter test needs only that its mass against the optimizer be at most 248/t. -/
theorem lowRank_flatPPT_combined_directional {ρ P : Operator}
    (hPPT : isPPT ρ) {s : ℝ} (hs : 0 < s) (hscale : ρ = (s : ℂ) • P)
    (hflat : ∀ i,
      (positiveSemidefinite_iff_matrix.mp hPPT.1.1).isHermitian.eigenvalues i = 0 ∨
      (positiveSemidefinite_iff_matrix.mp hPPT.1.1).isHermitian.eigenvalues i = s)
    (B : Operator) (hB : B.PosSemidef) (hQB : (1-P-B).PosSemidef)
    (y : Coord) (hy : y ∈ initialTiltBall) {t : ℝ} (ht : 0 < t)
    (v : Coord) :
    let q := inverseTiltedPath (positiveSemidefinite_iff_matrix.mp hPPT.1.1) y t
    let A := affineState pauliBasis q
    let V := chartDirection pauliBasis v
    (t * (B * V).trace.re / 248)^2 + t * traceLogCurvature ρ A V ≤
      dot (tiltedHessianCLM ρ t q v) v := by
  let hρ := positiveSemidefinite_iff_matrix.mp hPPT.1.1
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
  have hleak := inverseTiltedPath_flatPPT_supportLeakage hPPT hs hscale hflat y hy ht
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

#print axioms lowRank_flatPPT_combined_directional
end Vienna08
