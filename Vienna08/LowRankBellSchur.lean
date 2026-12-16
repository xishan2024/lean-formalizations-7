module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Matrix
namespace Vienna08

/-- Determinant desingularization of a single collapsing Hermitian block.
Each off-diagonal block is scaled by the same parameter as the scalar block. -/
theorem lowRank_det_one_dim_scaled_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) [Invertible D] (B : Matrix Unit ι ℂ)
    (C : Matrix ι Unit ℂ) (s u : ℂ) :
    (Matrix.fromBlocks (Matrix.of (fun _ _ : Unit => s*u)) (s • B) (s • C) D).det =
      D.det * (s * (u - s * (B * ⅟D * C) () ())) := by
  rw [Matrix.det_fromBlocks₂₂]
  congr 1
  rw [Matrix.det_unique]
  change s*u - (((s • B) * ⅟D) * (s • C)) () () = _
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,Matrix.smul_apply]
  simp only [smul_eq_mul]
  ring

theorem lowRank_log_real_scaled_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) [Invertible D] (B : Matrix Unit ι ℂ)
    (C : Matrix ι Unit ℂ) (s u d r : ℝ)
    (hD : D.det = (d : ℂ))
    (hR : (B * ⅟D * C) () () = (r : ℂ))
    (hd : 0 < d) (hs : 0 < s) (hu : 0 < u-s*r) :
    Real.log ((Matrix.fromBlocks (Matrix.of (fun _ _ : Unit => ((s*u : ℝ) : ℂ)))
      ((s:ℂ) • B) ((s:ℂ) • C) D).det.re) =
      Real.log d + Real.log s + Real.log (u-s*r) := by
  simp only [Complex.ofReal_mul]
  rw [lowRank_det_one_dim_scaled_schur,hD,hR, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul,Complex.ofReal_re]
  rw [Real.log_mul hd.ne' (mul_pos hs hu).ne', Real.log_mul hs.ne' hu.ne']
  ring

#print axioms lowRank_log_real_scaled_schur
end Vienna08
