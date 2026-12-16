module

public import Vienna08.EntropyConvexity

@[expose] public section

open Set Filter Matrix
open scoped BigOperators Topology ComplexOrder

namespace Vienna08

theorem clippedEntropy_spectral (ρ : Operator) (q : Coord) (n : ℕ)
    (hA : (affineState pauliBasis q).IsHermitian) :
    clippedEntropyObjective ρ n q =
      ∑ j : Basis, -clippedLog n (hA.eigenvalues j) *
        (((hA.eigenvectorUnitary : Operator)ᴴ * ρ * (hA.eigenvectorUnitary : Operator)) j j).re := by
  let U : Operator := hA.eigenvectorUnitary
  let d : Basis → ℂ := fun j => (clippedLog n (hA.eigenvalues j) : ℂ)
  unfold clippedEntropyObjective
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change -(ρ * (U * Matrix.diagonal d * Uᴴ)).trace.re = _
  have htrace : (ρ * (U * Matrix.diagonal d * Uᴴ)).trace =
      (Uᴴ * ρ * U * Matrix.diagonal d).trace := by
    calc
      _ = ((ρ * U * Matrix.diagonal d) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (ρ * U * Matrix.diagonal d)).trace :=
        Matrix.trace_mul_comm (ρ * U * Matrix.diagonal d) Uᴴ
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htrace]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_diagonal, Complex.re_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [d, U, Complex.mul_re, mul_comm]

theorem cfc_spectral_weight_pos {ρ : Operator} (hρ : ρ.PosDef)
    {A : Operator} (hA : A.IsHermitian) (j : Basis) :
    0 < (((hA.eigenvectorUnitary : Operator)ᴴ * ρ * (hA.eigenvectorUnitary : Operator)) j j).re := by
  let U : Operator := hA.eigenvectorUnitary
  have hU : IsUnit U := Unitary.isUnit_coe
  have hP := hρ.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hU)
  exact (Complex.pos_iff.mp (hP.diag_pos (i := j))).1

theorem spectral_weight_nonneg {ρ : Operator} (hρ : ρ.PosSemidef)
    {A : Operator} (hA : A.IsHermitian) (j : Basis) :
    0 ≤ (((hA.eigenvectorUnitary : Operator)ᴴ * ρ * (hA.eigenvectorUnitary : Operator)) j j).re :=
  (Complex.nonneg_iff.mp ((hρ.conjTranspose_mul_mul_same (hA.eigenvectorUnitary : Operator)).diag_nonneg (i := j))).1

theorem extendedEntropy_top_of_positive_kernel_weight {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hA : isDensity (affineState pauliBasis q))
    (hH : (affineState pauliBasis q).IsHermitian) {i : Basis} (hi : hH.eigenvalues i = 0)
    (hiw : 0 < (((hH.eigenvectorUnitary : Operator)ᴴ * ρ * (hH.eigenvectorUnitary : Operator)) i i).re) :
    extendedEntropyObjective ρ q = ⊤ := by
  let U : Operator := hH.eigenvectorUnitary
  let w : Basis → ℝ := fun j => ((Uᴴ * ρ * U) j j).re
  have hw (j : Basis) : 0 ≤ w j := spectral_weight_nonneg hρ hH j
  have hterm (n : ℕ) : Real.log ((n : ℝ) + 1) * w i ≤ clippedEntropyObjective ρ n q := by
    rw [clippedEntropy_spectral ρ q n hH]
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [← show -clippedLog n (hH.eigenvalues i) = Real.log ((n : ℝ) + 1) from by
      rw [clippedLog, hi, one_div, max_eq_left (inv_nonneg.mpr hn.le), Real.log_inv, neg_neg]]
    apply Finset.single_le_sum (f := fun j => -clippedLog n (hH.eigenvalues j) * w j)
      (fun j _ => ?_) (Finset.mem_univ i)
    refine mul_nonneg (neg_nonneg.mpr (Real.log_nonpos ?_ ?_)) (hw j)
    · exact (lt_of_lt_of_le (by positivity : 0 < 1 / ((n : ℝ) + 1)) (le_max_left _ _)).le
    · exact max_le (by rw [div_le_iff₀ hn]; simp) (density_eigenvalue_le_one hA hH j)
  by_contra hnt
  have hlt : extendedEntropyObjective ρ q < ⊤ := lt_of_le_of_ne le_top hnt
  obtain ⟨b, hb, _⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (b / w i))
  have hn' : Real.exp (b / w i) < (n : ℝ) + 1 := by linarith
  have hlog := (Real.lt_log_iff_exp_lt (show 0 < (n : ℝ) + 1 by positivity)).2 hn'
  have hb' : b < Real.log ((n : ℝ) + 1) * w i := (div_lt_iff₀ hiw).1 hlog
  have hle : (clippedEntropyObjective ρ n q : EReal) ≤ extendedEntropyObjective ρ q :=
    le_iSup (fun k : ℕ => (clippedEntropyObjective ρ k q : EReal)) n
  exact (not_lt_of_ge ((EReal.coe_le_coe_iff.mpr (hterm n)).trans hle))
    (hb.trans (EReal.coe_lt_coe_iff.mpr hb'))

theorem extendedEntropy_top_of_zeroEigenvalue {ρ : Operator} (hρ : ρ.PosDef)
    {q : Coord} (hA : isDensity (affineState pauliBasis q))
    (hH : (affineState pauliBasis q).IsHermitian) {i : Basis} (hi : hH.eigenvalues i = 0) :
    extendedEntropyObjective ρ q = ⊤ :=
  extendedEntropy_top_of_positive_kernel_weight hρ.posSemidef hA hH hi
    (cfc_spectral_weight_pos hρ hH i)

theorem extendedEntropy_finite_of_zero_kernel_weights {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hA : isDensity (affineState pauliBasis q))
    (hH : (affineState pauliBasis q).IsHermitian)
    (hzero : ∀ i, hH.eigenvalues i = 0 →
      (((hH.eigenvectorUnitary : Operator)ᴴ * ρ * (hH.eigenvectorUnitary : Operator)) i i).re = 0) :
    extendedEntropyObjective ρ q =
      ((∑ i : Basis, -Real.log (hH.eigenvalues i) *
        (((hH.eigenvectorUnitary : Operator)ᴴ * ρ * (hH.eigenvectorUnitary : Operator)) i i).re : ℝ) : EReal) := by
  let U : Operator := hH.eigenvectorUnitary
  let w : Basis → ℝ := fun j => ((Uᴴ * ρ * U) j j).re
  let μ := hH.eigenvalues
  let safeEigen := fun (i : Basis) => if μ i = 0 then (1 : ℝ) else μ i
  have hμ (i : Basis) : 0 ≤ μ i := (positiveSemidefinite_iff_matrix.mp hA.1).eigenvalues_nonneg i
  have hsafeEigen (i : Basis) : 0 < safeEigen i := by
    by_cases hz : μ i = 0
    · simp [safeEigen,hz]
    · simpa [safeEigen,hz] using lt_of_le_of_ne (hμ i) (Ne.symm hz)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset Basis) safeEigen Finset.univ_nonempty
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (hsafeEigen i)
  have hcut (j : Basis) (hj : μ j ≠ 0) : 1 / ((n : ℝ) + 1) ≤ μ j := by
    have hh := hn.le.trans (hi j (Finset.mem_univ j))
    simpa [safeEigen,hj] using hh
  change (⨆ k : ℕ, (clippedEntropyObjective ρ k q : EReal)) =
    ((∑ j : Basis, -Real.log (μ j) * w j : ℝ) : EReal)
  apply le_antisymm
  · apply iSup_le
    intro k
    apply EReal.coe_le_coe_iff.mpr
    rw [clippedEntropy_spectral ρ q k hH]
    apply Finset.sum_le_sum
    intro j _
    change -clippedLog k (μ j) * w j ≤ -Real.log (μ j) * w j
    by_cases hz : μ j = 0
    · have hw := hzero j hz
      simp [w,U,hw]
    · have hp := lt_of_le_of_ne (hμ j) (Ne.symm hz)
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg (Real.log_le_log hp (le_max_right _ _))) (spectral_weight_nonneg hρ hH j)
  · apply le_trans _ (le_iSup (fun k : ℕ => (clippedEntropyObjective ρ k q : EReal)) n)
    apply EReal.coe_le_coe_iff.mpr
    rw [clippedEntropy_spectral ρ q n hH]
    apply Finset.sum_le_sum
    intro j _
    change -Real.log (μ j) * w j ≤ -clippedLog n (μ j) * w j
    by_cases hz : μ j = 0
    · have hw := hzero j hz
      simp [w,U,hw]
    · rw [clippedLog, max_eq_right (hcut j hz)]

end Vienna08
