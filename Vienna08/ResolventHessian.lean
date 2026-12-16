module

public import Vienna08.TraceLogGradient

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Vienna08

/-- The second variation of the negative logarithm has a positive resolvent kernel. -/
theorem resolventHessian_psd {R V : Operator} (hR : R.PosSemidef) (hV : V.IsHermitian) :
    (R * V * R * V * R).PosSemidef := by
  simpa only [conjTranspose_mul, hR.isHermitian.eq, hV.eq, Matrix.mul_assoc]
    using hR.conjTranspose_mul_mul_same (V * R)

theorem resolventHessian_ne_zero {R V : Operator} (hR : R.PosDef) (hV : V.IsHermitian)
    (hv : V ≠ 0) : R * V * R * V * R ≠ 0 := by
  intro h
  have hre : (V * R)ᴴ * R * (V * R) = 0 := by
    simpa only [conjTranspose_mul, hR.isHermitian.eq, hV.eq, Matrix.mul_assoc] using h
  have hz (x : Basis → ℂ) : (V * R) *ᵥ x = 0 := by
    by_contra hx
    have hq : 0 < star x ⬝ᵥ (((V * R)ᴴ * R * (V * R)) *ᵥ x) := by
      simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using hR.dotProduct_mulVec_pos hx
    rw [hre, zero_mulVec, dotProduct_zero] at hq
    exact (lt_irrefl _) hq
  have he : V * R = 0 := by
    ext i j
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply] using
      congrFun (hz (Pi.single j 1)) i
  have hi := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
  apply hv
  calc
    V = (V * R) * R⁻¹ := by rw [Matrix.mul_assoc, hi, mul_one]
    _ = 0 := by rw [he, zero_mul]

end Vienna08
