module
public import Vienna08.LowRankBellComparator

@[expose] public section
open Matrix Set
open scoped ComplexOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 800000

theorem lowRank_tilt_abs_dot_bound {y q : Coord} (hy : y ∈ initialTiltBall)
    (hq : q ∈ strictDomain pauliBasis) : |dot y q| ≤ 120 := by
  have hy' : ‖y‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    have hs : y i * y i ≤ dot y y :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
    have ht : dot y y ≤ 1 := hy
    have hx : |y i| * |y i| = y i*y i := by
      rw [← abs_mul,abs_of_nonneg (mul_self_nonneg _)]
    nlinarith only [hs,ht,hx,abs_nonneg (y i)]
  have hq' : ‖q‖ ≤ 8 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 8)).mpr
    intro i
    simpa only [Real.norm_eq_abs] using strictDomain_coordinate_bound hq i
  have h := mul_le_mul hy' hq' (norm_nonneg q) (by norm_num : (0:ℝ) ≤ 1)
  have hdot := abs_dot_le_norm_coord y q
  nlinarith only [h,hdot]

/-- A comparator costing a single logarithm forces the regular barrier
factor to stay uniformly positive when the other factor is O(1/t). -/
theorem lowRank_central_det_interior_of_one_active_barrier {ρ : Operator} (hρ : ρ.PosSemidef)
    {t E M c C : ℝ} (ht : 0 < t) (hc : 0 < c) (hC : 0 < C)
    {y : Coord} (hy : y ∈ initialTiltBall)
    {r : Coord} (hr : r ∈ strictDomain pauliBasis)
    (hL : E ≤ entropyObjective ρ (inverseTiltedPath hρ y t))
    (hU : entropyObjective ρ r ≤ E+M/t)
    (hR : c/t ≤ (affineState pauliBasis r).det.re *
      (partialTranspose (affineState pauliBasis r)).det.re)
    (hDecay : (partialTranspose (affineState pauliBasis (inverseTiltedPath hρ y t))).det.re ≤ C/t) :
    Real.exp (Real.log c - Real.log C - M - 240) ≤
      (affineState pauliBasis (inverseTiltedPath hρ y t)).det.re ∧
    Real.exp (Real.log c - M - 240)/t ≤
      (partialTranspose (affineState pauliBasis (inverseTiltedPath hρ y t))).det.re := by
  let q := inverseTiltedPath hρ y t
  let A := affineState pauliBasis q
  let B := partialTranspose A
  let Ar := affineState pauliBasis r
  let Br := partialTranspose Ar
  have hq := (inverseTiltedPath_min hρ y t ht.le).1
  have hqp := (inverseTiltedPath_min hρ y t ht.le).2 hr
  have hAP : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hBP : B.PosDef := positiveDefinite_iff_matrix.mp hq.2
  have hArP : Ar.PosDef := positiveDefinite_iff_matrix.mp hr.1
  have hBrP : Br.PosDef := positiveDefinite_iff_matrix.mp hr.2
  have hAp := (Complex.pos_iff.mp hAP.det_pos).1
  have hBp := (Complex.pos_iff.mp hBP.det_pos).1
  have hArp := (Complex.pos_iff.mp hArP.det_pos).1
  have hBrp := (Complex.pos_iff.mp hBrP.det_pos).1
  have htilt := le_abs_self (dot y q) |>.trans (lowRank_tilt_abs_dot_bound hy hq)
  have htilt' := neg_le_abs (dot y r) |>.trans (lowRank_tilt_abs_dot_bound hy hr)
  change E ≤ entropyObjective ρ q at hL
  have hUpper : t * entropyObjective ρ r ≤ t*E+M := by
    have h := mul_le_mul_of_nonneg_left hU ht.le
    have h₁ : t * (E+M/t) = t*E+M := by field_simp
    exact h.trans_eq h₁
  have hLower := mul_le_mul_of_nonneg_left hL ht.le
  change -Real.log A.det.re - Real.log B.det.re + t * entropyObjective ρ q - dot y q ≤
    -Real.log Ar.det.re - Real.log Br.det.re + t * entropyObjective ρ r - dot y r at hqp
  have hlogR := Real.log_le_log (div_pos hc ht) hR
  rw [Real.log_mul hArp.ne' hBrp.ne', Real.log_div hc.ne' ht.ne'] at hlogR
  have hmain : Real.log c - Real.log t - M - 240 ≤ Real.log A.det.re + Real.log B.det.re := by
    linarith only [hlogR,hLower,hUpper,hqp,htilt,htilt']
  have hlogB := Real.log_le_log hBp hDecay
  rw [Real.log_div hC.ne' ht.ne'] at hlogB
  have hB1 : Real.log c - Real.log C - M - 240 ≤ Real.log A.det.re := by
    linarith only [hmain,hlogB]
  have hAmax := lowRank_density_det_re_le_one hAP.posSemidef (affinePauli_trace q)
  have hlogA := Real.log_nonpos hAp.le hAmax
  have hB2 : Real.log c - M - 240 - Real.log t ≤ Real.log B.det.re := by
    linarith only [hmain,hlogA]
  refine ⟨(Real.exp_le_exp.mpr hB1).trans_eq (Real.exp_log hAp),?_⟩
  have hExp := Real.exp_le_exp.mpr hB2
  rw [Real.exp_sub,Real.exp_log ht,Real.exp_log hBp] at hExp
  exact hExp

#print axioms lowRank_central_det_interior_of_one_active_barrier

theorem lowRankBellReg_det_pair_lower {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) :
    e/221184 ≤ (lowRankBellReg e).det.re * (partialTranspose (lowRankBellReg e)).det.re := by
  let c := (2+e)/12
  let d := (1-e)/3
  let k := (4-e)/12
  have hc : 0 < c := by dsimp [c]; linarith
  have hk : 0 < k := by dsimp [k]; linarith
  have hc' : (1/6 : ℝ) ≤ c := by dsimp [c]; linarith
  have hk' : (1/4 : ℝ) ≤ k := by dsimp [k]; linarith
  have he : k-d = e/4 := by dsimp [k,d]; ring
  have hcd : 1/4 ≤ c+d := by dsimp [c,d]; linarith
  have hdA : (lowRankBellReg e).det.re = c^3 * (c+d) := by
    have h := congrArg Complex.re (lowRank_det_affine_rank_one (lowRankSchmidtVec (1/2) (1/2))
      lowRankBellInput_trace (c : ℂ) (d : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne'))
    change (lowRankBellReg e).det.re = _
    simpa only [← Complex.ofReal_add,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re, lowRankBellReg, lowRankBellInput, lowRankSchmidtPure,c,d] using h
  have hdB : (partialTranspose (lowRankBellReg e)).det.re = k^3 * (e/4) := by
    rw [lowRankBellReg_pt]
    have h := congrArg Complex.re (lowRank_det_affine_rank_one lowRankBellAntisymmetricVec
      lowRankBellAntisymmetric_trace (k : ℂ) ((-d : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hk.ne'))
    change (((k : ℂ) • (1 : Operator) - (d : ℂ) • lowRankBellAntisymmetricProj)).det.re = _
    rw [sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg]
    simpa only [← Complex.ofReal_add,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,
      ← sub_eq_add_neg,he,lowRankBellAntisymmetricProj] using h
  have h₁ : (1/864 : ℝ) ≤ c^3 * (c+d) := by
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/6) hc' 3)
      hcd (by norm_num : (0:ℝ) ≤ 1/4) (by positivity : 0 ≤ c^3)
    norm_num at h ⊢
    exact h
  have h₂ : e/256 ≤ k^3*(e/4) := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hk' 3)
      (by positivity : 0 ≤ e/4)
    convert h using 1 <;> ring
  rw [hdA,hdB]
  have H := mul_le_mul h₁ h₂ (by positivity : 0 ≤ e/256) (by positivity : 0 ≤ c^3*(c+d))
  convert H using 1 <;> ring

theorem lowRankBellReg_entropy_upper {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) :
    -traceLog lowRankBellInput (lowRankBellReg e) ≤ -Real.log (1/2 : ℝ) + e := by
  rw [lowRankBellReg_traceLog he0 he1]
  have hden : 0 < ((2-e)/4 : ℝ) := by linarith
  have hratio := Real.log_le_sub_one_of_pos (div_pos (by norm_num : 0 < (1/2 : ℝ)) hden)
  rw [Real.log_div (by norm_num : (1/2 : ℝ) ≠ 0) hden.ne'] at hratio
  have h : (1/2 : ℝ) / ((2-e)/4) - 1 ≤ e := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hden).2
    have h := mul_nonneg he0.le (sub_nonneg.mpr he1)
    nlinarith only [h]
  linarith only [hratio,h]

theorem lowRankBell_path_det_interiors (y : Coord) (hy : y ∈ initialTiltBall)
    {t : ℝ} (ht' : 1 ≤ t) :
    let hρ := lowRankSchmidtPure_psd (1/2) (1/2)
    let A := affineState pauliBasis (inverseTiltedPath hρ y t)
    Real.exp (Real.log (1/221184) - Real.log 124 - 241) ≤ A.det.re ∧
      Real.exp (Real.log (1/221184) - 241) / t ≤ (partialTranspose A).det.re := by
  let hρ : lowRankBellInput.PosSemidef := lowRankSchmidtPure_psd (1/2) (1/2)
  let q := inverseTiltedPath hρ y t
  let A := affineState pauliBasis q
  let e := t⁻¹
  let r := pauliCoordinates (lowRankBellReg e)
  have ht : 0 < t := zero_lt_one.trans_le ht'
  have he0 : 0 < e := inv_pos.mpr ht
  have he1 : e ≤ 1 := (inv_le_one₀ ht).mpr ht'
  have hReg := lowRankBellReg_strict he0 he1
  have hAff : affineState pauliBasis r = lowRankBellReg e :=
    affinePauli_reconstruct hReg.2.1.1 hReg.1
  have hr : r ∈ strictDomain pauliBasis := by
    change positiveDefinite (affineState pauliBasis r) ∧ positiveDefinite (partialTranspose (affineState pauliBasis r))
    rw [hAff]
    exact hReg.2
  have hq := (inverseTiltedPath_min hρ y t ht.le).1
  have ht₁ := entropyObjective_tangent_support_bound hρ lowRankBellInput_trace hq
    (show 0 < (1/2 : ℝ) by norm_num)
  have hpt := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg lowRankBellAntisymmetricProj_psd
    (positiveDefinite_iff_matrix.mp hq.2).posSemidef)).1
  rw [lowRankBell_partialTranspose_face_trace (show A.trace = 1 from affinePauli_trace q)] at hpt
  have hL : -Real.log (1/2 : ℝ) ≤ entropyObjective lowRankBellInput q := by
    change 0 ≤ 1/2 - (lowRankBellInput*A).trace.re at hpt
    change 1 - Real.log (1/2 : ℝ) - (lowRankBellInput*A).trace.re / (1/2 : ℝ) ≤
      entropyObjective lowRankBellInput q at ht₁
    norm_num [div_eq_mul_inv] at ht₁
    linarith only [hpt,ht₁]
  have hU : entropyObjective lowRankBellInput r ≤ -Real.log (1/2 : ℝ) + 1/t := by
    unfold entropyObjective
    rw [hAff]
    simpa only [e,one_div] using lowRankBellReg_entropy_upper he0 he1
  have hR : (1/221184 : ℝ)/t ≤ (affineState pauliBasis r).det.re *
      (partialTranspose (affineState pauliBasis r)).det.re := by
    rw [hAff]
    have H := lowRankBellReg_det_pair_lower he0 he1
    convert H using 1
    dsimp [e]
    ring
  have hDecay := lowRankBell_PT_det_upper y hy ht
  have hh := lowRank_central_det_interior_of_one_active_barrier hρ ht
    (show 0 < (1/221184 : ℝ) by norm_num) (show 0 < (124 : ℝ) by norm_num)
    hy hr hL hU hR hDecay
  have hrw (x : ℝ) : x-1-240=x-241 := by ring
  change Real.exp (Real.log (1/221184) - Real.log 124 - 241) ≤ A.det.re ∧
    Real.exp (Real.log (1/221184) - 241) / t ≤ (partialTranspose A).det.re
  simpa only [hrw] using hh

#print axioms lowRankBell_path_det_interiors
end Vienna08
