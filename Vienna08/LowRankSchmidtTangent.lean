module
public import Vienna08.LowRankSchmidtSpectral

@[expose] public section

open Matrix Set Filter
open scoped ComplexOrder Topology ENNReal

namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

noncomputable def lowRankSchmidtRegSpectrum (a b e : ℝ) (i : Basis) : ℝ :=
  (1-e) * lowRankSchmidtSpectrum a b i + e/4

noncomputable def lowRankSchmidtRegCoord (a b e : ℝ) : Coord :=
  pauliCoordinates (mixWithCenter e (lowRankSchmidtDiagonal a b))

theorem lowRankSchmidt_reg_affine {a b e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (he : 0 < e) (he' : e ≤ 1) :
    affineState pauliBasis (lowRankSchmidtRegCoord a b e) =
      diagonal (fun i => (lowRankSchmidtRegSpectrum a b e i : ℂ)) := by
  let D := lowRankSchmidtDiagonal a b
  have h := mixWithCenter_strictPPT (lowRankSchmidtDiagonal_ppt ha hb hab) he he'
  have hEq := affinePauli_reconstruct h.2.1.1 h.1
  change affineState pauliBasis (pauliCoordinates (mixWithCenter e D)) = _
  rw [hEq]
  rw [mixWithCenter,maximallyMixed_eq_smul_one]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [D,lowRankSchmidtDiagonal,lowRankSchmidtRegSpectrum,Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq,Complex.real_smul]
    push_cast
    ring
  · simp [D,lowRankSchmidtDiagonal,Matrix.diagonal_apply_ne _ hij,Matrix.one_apply, hij]

theorem lowRankSchmidt_reg_strict {a b e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (he : 0 < e) (he' : e ≤ 1) :
    lowRankSchmidtRegCoord a b e ∈ strictDomain pauliBasis := by
  have h := mixWithCenter_strictPPT (lowRankSchmidtDiagonal_ppt ha hb hab) he he'
  have haff := affinePauli_reconstruct h.2.1.1 h.1
  change positiveDefinite (affineState pauliBasis (pauliCoordinates _)) ∧
    positiveDefinite (partialTranspose (affineState pauliBasis (pauliCoordinates _)))
  rw [haff]
  exact h.2

theorem lowRankSchmidt_regSpectrum_pos {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 < e) (he' : e ≤ 1) (i : Basis) : 0 < lowRankSchmidtRegSpectrum a b e i := by
  have h : 0 ≤ lowRankSchmidtSpectrum a b i := by
    unfold lowRankSchmidtSpectrum
    split_ifs <;> positivity
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he') h) (by positivity)

noncomputable def lowRankSchmidtEntropy (a b : ℝ) := -a * Real.log a - b * Real.log b

private theorem lowRank_schmidt_reg_epsilon_limit :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
  (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
    (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)).const_div_atTop 1

private theorem lowRank_schmidt_reg_spectrum_limit {a b : ℝ} (i : Basis) :
    Tendsto (fun n : ℕ => lowRankSchmidtRegSpectrum a b (1 / ((n : ℝ)+1)) i) atTop
      (𝓝 (lowRankSchmidtSpectrum a b i)) := by
  have h := lowRank_schmidt_reg_epsilon_limit
  simpa [lowRankSchmidtRegSpectrum] using
    (((tendsto_const_nhds (x := (1:ℝ))).sub h).mul_const (lowRankSchmidtSpectrum a b i)).add
      (h.div_const 4)

theorem lowRankSchmidt_reg_entropy_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) :
    Tendsto (fun n : ℕ => entropyObjective (lowRankSchmidtPure a b)
      (lowRankSchmidtRegCoord a b (1 / ((n : ℝ)+1)))) atTop (𝓝 (lowRankSchmidtEntropy a b)) := by
  let e := fun n : ℕ => 1 / ((n : ℝ)+1)
  have h₁ : Tendsto (fun n => lowRankSchmidtRegSpectrum a b (e n) (0,0)) atTop (𝓝 a) := by
    simpa [lowRankSchmidtSpectrum,e] using
      (lowRank_schmidt_reg_spectrum_limit (a := a) (b := b) ((0,0):Basis))
  have h₂ : Tendsto (fun n => lowRankSchmidtRegSpectrum a b (e n) (1,1)) atTop (𝓝 b) := by
    simpa [lowRankSchmidtSpectrum,e] using
      (lowRank_schmidt_reg_spectrum_limit (a := a) (b := b) ((1,1):Basis))
  have ht := ((h₁.log ha.ne').const_mul (-a)).sub ((h₂.log hb.ne').const_mul b)
  apply ht.congr'
  filter_upwards with n
  have h0 : 0 < e n := by dsimp [e]; positivity
  have h1 : e n ≤ 1 := by
    dsimp [e]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  exact (lowRankSchmidt_entropy_diagonal ha.le hb.le _ (lowRankSchmidt_regSpectrum_pos
    ha.le hb.le h0 h1) (lowRankSchmidt_reg_affine ha.le hb.le hab h0 h1)).symm

theorem lowRankSchmidt_path_entropy_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (y : Coord) (hy : y ∈ initialTiltBall) {t : ℝ} (ht : 0 < t) :
    entropyObjective (lowRankSchmidtPure a b)
      (inverseTiltedPath (lowRankSchmidtPure_psd a b) y t) - lowRankSchmidtEntropy a b ≤ 248/t := by
  let ρ := lowRankSchmidtPure a b
  let hρ := lowRankSchmidtPure_psd a b
  let q := inverseTiltedPath hρ y t
  let e := fun n : ℕ => 1 / ((n : ℝ)+1)
  have hq := inverseTiltedPath_min hρ y t ht.le
  apply (le_div_iff₀ ht).2
  rw [mul_comm]
  have hlim := (tendsto_const_nhds (x := entropyObjective ρ q)).sub
    (lowRankSchmidt_reg_entropy_limit ha hb hab)
  apply le_of_tendsto' (hlim.const_mul t)
  intro n
  have he : 0 < e n := by dsimp [e]; positivity
  have he' : e n ≤ 1 := by
    dsimp [e]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hgap := tiltedObjective_gap_to_strict hρ ht hq.1
    (lowRankSchmidt_reg_strict ha.le hb.le hab he he') hq.2
  have hY (i : Fin 15) : |y i| ≤ 1 := by
    have hb : ∑ j, y j * y j ≤ 1 := hy
    have hle : y i * y i ≤ ∑ j, y j * y j :=
      Finset.single_le_sum (f := fun j => y j * y j)
        (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
    have hs : |y i| * |y i| ≤ 1 := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (y i))]
      exact hle.trans hb
    nlinarith [abs_nonneg (y i)]
  have hsum : (∑ i, |y i|) ≤ 15 :=
    (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 15))) => hY i).trans_eq (by simp)
  linarith only [hgap,hsum]

#print axioms lowRankSchmidt_path_entropy_upper
noncomputable def lowRankSchmidtCrossCoeff (a b : ℝ) : ℝ :=
  Real.sqrt (a*b) * scalarLogDivDiff a b

theorem lowRankSchmidt_support_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hne : a ≠ b) {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    let A := affineState pauliBasis q
    lowRankSchmidtEntropy a b + 1 - ((A (0,0) (0,0)).re + (A (1,1) (1,1)).re +
      2 * lowRankSchmidtCrossCoeff a b * (A (0,0) (1,1)).re) ≤
      entropyObjective (lowRankSchmidtPure a b) q := by
  let A := affineState pauliBasis q
  let ρ := lowRankSchmidtPure a b
  let hρ := lowRankSchmidtPure_psd a b
  let e := fun n : ℕ => 1 / ((n : ℝ)+1)
  let s := fun n => lowRankSchmidtRegSpectrum a b (e n)
  let r := fun n => lowRankSchmidtRegCoord a b (e n)
  let V := fun n => A - affineState pauliBasis (r n)
  let C := lowRankSchmidtCrossCoeff a b
  have h₁ : Tendsto (fun n => s n (0,0)) atTop (𝓝 a) := by
    simpa [s,e,lowRankSchmidtSpectrum] using
      (lowRank_schmidt_reg_spectrum_limit (a := a) (b := b) ((0,0):Basis))
  have h₂ : Tendsto (fun n => s n (1,1)) atTop (𝓝 b) := by
    simpa [s,e,lowRankSchmidtSpectrum] using
      (lowRank_schmidt_reg_spectrum_limit (a := a) (b := b) ((1,1):Basis))
  have hneF : ∀ᶠ n in atTop, s n (0,0) - s n (1,1) ≠ 0 :=
    (h₁.sub h₂).eventually_ne (sub_ne_zero.mpr hne)
  have hL : Tendsto (fun n => scalarLogDivDiff (s n (0,0)) (s n (1,1))) atTop
      (𝓝 (scalarLogDivDiff a b)) := by
    have ht := ((h₁.log ha.ne').sub (h₂.log hb.ne')).div (h₁.sub h₂) (sub_ne_zero.mpr hne)
    rw [scalarLogDivDiff,ite_eq_right hne]
    apply ht.congr'
    filter_upwards [hneF] with n hn
    exact (ite_eq_right (sub_ne_zero.mp hn)).symm
  have hpos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hle (n : ℕ) : e n ≤ 1 := by
    dsimp [e]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hA (n : ℕ) : affineState pauliBasis (r n) = diagonal (fun i => (s n i : ℂ)) :=
    lowRankSchmidt_reg_affine ha.le hb.le hab (hpos n) (hle n)
  have hrr (n : ℕ) : r n ∈ strictDomain pauliBasis :=
    lowRankSchmidt_reg_strict ha.le hb.le hab (hpos n) (hle n)
  have dlimit₁ : Tendsto (fun n => (a / s n (0,0)) *
      ((A (0,0) (0,0)).re - s n (0,0))) atTop (𝓝 ((A (0,0) (0,0)).re-a)) := by
    simpa only [Pi.div_apply,div_self ha.ne',one_mul] using
      ((tendsto_const_nhds (x := a)).div h₁ ha.ne').mul
        ((tendsto_const_nhds (x := (A (0,0) (0,0)).re)).sub h₁)
  have dlimit₂ : Tendsto (fun n => (b / s n (1,1)) *
      ((A (1,1) (1,1)).re - s n (1,1))) atTop (𝓝 ((A (1,1) (1,1)).re-b)) := by
    simpa only [Pi.div_apply,div_self hb.ne',one_mul] using
      ((tendsto_const_nhds (x := b)).div h₂ hb.ne').mul
        ((tendsto_const_nhds (x := (A (1,1) (1,1)).re)).sub h₂)
  have dlimit₃ := (hL.const_mul (Real.sqrt (a*b))).mul_const
    ((A (0,0) (1,1)).re + (A (1,1) (0,0)).re)
  have dlimit : Tendsto (fun n =>
      (ρ * dLog (affineState pauliBasis (r n)) (V n)).trace.re) atTop
      (𝓝 (((A (0,0) (0,0)).re-a)+((A (1,1) (1,1)).re-b) +
        C * ((A (0,0) (1,1)).re + (A (1,1) (0,0)).re))) := by
    apply ((dlimit₁.add dlimit₂).add dlimit₃).congr'
    filter_upwards with n
    have h01 : ((0,0):Basis) ≠ (1,1) := by decide
    change _ = (lowRankSchmidtPure a b * dLog (affineState pauliBasis (r n))
      (A-affineState pauliBasis (r n))).trace.re
    rw [hA, lowRankSchmidt_trace_dLog_diagonal ha.le hb.le _
      (lowRankSchmidt_regSpectrum_pos ha.le hb.le (hpos n) (hle n))]
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ h01, Matrix.diagonal_apply_ne _ (Ne.symm h01),
      Complex.sub_re, Complex.ofReal_re, Complex.zero_re, sub_zero]
    rfl
  have hl := (lowRankSchmidt_reg_entropy_limit ha hb hab).sub dlimit
  have hsupp := le_of_tendsto' hl (fun n => by
    have h := entropyObjective_support_positive hρ (hrr n) hq
    change entropyObjective ρ (r n) -
      (ρ * dLog (affineState pauliBasis (r n)) (V n)).trace.re ≤ entropyObjective ρ q
    linarith only [h])
  have hHerm : A.IsHermitian := hermitian_iff_matrix.mp (affinePauli_hermitian q)
  have hc : (A (1,1) (0,0)).re = (A (0,0) (1,1)).re := by
    exact (congrArg Complex.re (hHerm.apply (0,0) (1,1))).trans (by simp)
  change lowRankSchmidtEntropy a b + 1 - ((A (0,0) (0,0)).re + (A (1,1) (1,1)).re +
    2 * C * (A (0,0) (1,1)).re) ≤ entropyObjective ρ q
  rw [hc] at hsupp
  linarith only [hab,hsupp,show C*((A (0,0) (1,1)).re + (A (0,0) (1,1)).re)
    = 2*C*(A (0,0) (1,1)).re by ring]

theorem lowRankSchmidt_crossCoeff_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ lowRankSchmidtCrossCoeff a b := by
  unfold lowRankSchmidtCrossCoeff
  apply mul_nonneg (Real.sqrt_nonneg _)
  rw [← scalar_logDivDiff_integral ha hb]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u hu
  have h₁ := scalarLogSegment_pos ha hu
  have h₂ := scalarLogSegment_pos hb hu
  exact div_nonneg zero_le_one (mul_nonneg h₁.le h₂.le)

theorem lowRankSchmidt_NPT_supportLeakage {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hne : a ≠ b) (y : Coord) (hy : y ∈ initialTiltBall) {t : ℝ} (ht : 0 < t) :
    lowRankSchmidtComplementMass
      (affineState pauliBasis (inverseTiltedPath (lowRankSchmidtPure_psd a b) y t)) ≤
        248 / ((1 - lowRankSchmidtCrossCoeff a b) * t) := by
  let hρ := lowRankSchmidtPure_psd a b
  let q := inverseTiltedPath hρ y t
  have hq := (inverseTiltedPath_min hρ y t ht.le).1
  have hqP : q ∈ pptPauliDomain := by rw [← closure_strictPauliDomain]; exact subset_closure hq
  have h1 := lowRankSchmidt_path_entropy_upper ha hb hab y hy ht
  have h2 := lowRankSchmidt_support_bound ha hb hab hne hq
  have h3 := lowRank_Schmidt_witness_leakage (show isPPT (affineState pauliBasis q) from hqP)
    (lowRankSchmidt_crossCoeff_nonneg ha hb)
  have hc : 0 < 1 - lowRankSchmidtCrossCoeff a b :=
    sub_pos.mpr (lowRank_log_mean_coefficient_lt_one ha hb hne)
  apply (le_div_iff₀ (mul_pos hc ht)).2
  have hle : (1 - lowRankSchmidtCrossCoeff a b) *
      lowRankSchmidtComplementMass (affineState pauliBasis q) ≤ 248/t := by
    linarith only [h1,h2,h3]
  have hh := (le_div_iff₀ ht).1 hle
  convert hh using 1
  ring

#print axioms lowRankSchmidt_support_bound
#print axioms lowRankSchmidt_NPT_supportLeakage
end Vienna08
