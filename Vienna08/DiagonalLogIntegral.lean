module

public import Vienna08.ScalarLogIntegral
public import Vienna08.MatrixResolvent

@[expose] public section

namespace Vienna08

theorem logSegment_diagonal (s : Basis → ℝ) (u : ℝ) :
    logSegment (Matrix.diagonal (fun i => (s i : ℂ))) u =
      Matrix.diagonal (fun i => ((1 - u + u * s i : ℝ) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [logSegment, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_add, Complex.ofReal_mul]
  · simp [logSegment, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal, h]

theorem logIntegrand_diagonal (s : Basis → ℝ) (hs : ∀ i, 0 < s i)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (Matrix.diagonal (fun i => (s i : ℂ)) - (1 : Operator)) *
        (logSegment (Matrix.diagonal (fun i => (s i : ℂ))) u)⁻¹ =
      Matrix.diagonal (fun i => (((s i - 1) / (1 - u + u * s i) : ℝ) : ℂ)) := by
  let d : Basis → ℂ := fun i => ((1 - u + u * s i : ℝ) : ℂ)
  have hd : ∀ i, d i ≠ 0 := fun i => by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (scalarLogSegment_pos (hs i) hu))
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    exact mul_inv_cancel₀ (hd i)
  rw [logSegment_diagonal, hinv, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  simp [d, Complex.ofReal_sub, div_eq_mul_inv]

theorem resolventLog_diagonal (s : Basis → ℝ) (hs : ∀ i, 0 < s i) :
    resolventLog (Matrix.diagonal (fun i => (s i : ℂ))) =
      Matrix.diagonal (fun i => (Real.log (s i) : ℂ)) := by
  ext i j
  unfold resolventLog
  calc
    (∫ u in (0 : ℝ)..1, _) =
        ∫ u in (0 : ℝ)..1, Matrix.diagonal
          (fun k => (((s k - 1) / (1 - u + u * s k) : ℝ) : ℂ)) i j := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact congrArg (fun M : Operator => M i j)
        (logIntegrand_diagonal s hs u ((Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ hu))
    _ = _ := by
      by_cases h : i = j
      · subst j
        simp only [Matrix.diagonal_apply_eq]
        rw [intervalIntegral.integral_ofReal, scalar_log_integral (hs i)]
      · simp [Matrix.diagonal, h]

end Vienna08
