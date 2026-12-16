module
public import Vienna08.LowRankBellBlockCompression

@[expose] public section
open Matrix Set
open scoped MatrixOrder ComplexOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

theorem lowRankBell_block_add (A B : Operator) :
    lowRankBellBlock (A+B) = lowRankBellBlock A + lowRankBellBlock B := by
  unfold lowRankBellBlock
  rw [mul_add,add_mul]
  rfl

theorem lowRankBell_block_pd {A : Operator} (hA : A.PosDef) :
    (lowRankBellBlock A).PosDef := by
  have hu : Function.Injective lowRankBellChange.mulVec := by
    intro x y he
    have hh := congrArg (fun v => lowRankBellChangeᴴ *ᵥ v) he
    change lowRankBellChangeᴴ *ᵥ (lowRankBellChange *ᵥ x) = lowRankBellChangeᴴ *ᵥ (lowRankBellChange *ᵥ y) at hh
    simp only [Matrix.mulVec_mulVec,lowRankBell_change_star_mul,Matrix.one_mulVec] at hh
    exact hh
  exact (hA.conjTranspose_mul_mul_same hu).submatrix lowRankBellBasisIndex.injective

theorem lowRankBell_pt_compression_pd_on_face {z : Coord} (hz : z ∈ lowRankBellLimitFaceInterior) :
    (lowRankBellPTBlock z).toBlocks₂₂.PosDef := by
  have hh := (lowRankBell_block_pd hz.2.2).submatrix
    (Sum.inr_injective : Function.Injective (Sum.inr : Fin 3 → LowRankBellIndex))
  rw [lowRankBell_block_add,lowRankBell_block_projection] at hh
  convert hh using 1
  ext i j
  change _ = _ + Matrix.single (Sum.inl ()) (Sum.inl ()) (1:ℂ) (Sum.inr i) (Sum.inr j)
  simp [Matrix.single_apply]; rfl

noncomputable abbrev lowRankBellPTCompression (q : Coord) : Matrix (Fin 3) (Fin 3) ℂ :=
  (lowRankBellPTBlock q).toBlocks₂₂

noncomputable def lowRankBellSchurEnergy (q : Coord) (v : lowRankBellTransverse) : ℝ :=
  ((lowRankBellPTDirectionBlock v).toBlocks₁₂ * (lowRankBellPTCompression q)⁻¹ *
    (lowRankBellPTDirectionBlock v).toBlocks₂₁) () () |>.re

/-- Exact rescaled positive scalar factor of the determinant of the actual
partial transpose. The matrix inverse here is defined on the 3×3 compression
that stays positive at the Bell face. -/
theorem lowRankBell_scaled_det_real {z : Coord} (hz : z ∈ lowRankBellLimitFace)
    (σ u : ℝ) (v : lowRankBellTransverse)
    (hD : (lowRankBellPTCompression (lowRankBellScaledCoordinates z σ u v)).PosDef) :
    let q := lowRankBellScaledCoordinates z σ u v
    (partialTranspose (affineState pauliBasis q)).det.re =
      (lowRankBellPTCompression q).det.re * (σ * (u - σ * lowRankBellSchurEnergy q v)) := by
  let q := lowRankBellScaledCoordinates z σ u v
  let D := lowRankBellPTCompression q
  let B := (lowRankBellPTDirectionBlock v).toBlocks₁₂
  let C := (lowRankBellPTDirectionBlock v).toBlocks₂₁
  let I : Invertible D := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit |> Matrix.invertibleOfIsUnitDet _
  letI := I
  have he : ⅟D = D⁻¹ := Matrix.invOf_eq_nonsing_inv D
  have hreal : D.det.im = 0 := (Complex.pos_iff.mp hD.det_pos).2.symm
  change (partialTranspose (affineState pauliBasis q)).det.re = D.det.re * _
  rw [← lowRankBell_block_det (partialTranspose (affineState pauliBasis q))]
  change (lowRankBellPTBlock q).det.re = _
  rw [lowRankBell_scaled_pt_fromBlocks hz σ u v]
  change (Matrix.fromBlocks (Matrix.of (fun _ _ : Unit => ((σ*u:ℝ):ℂ)))
      ((σ:ℂ) • B) ((σ:ℂ) • C) D).det.re = _
  rw [Complex.ofReal_mul,lowRank_det_one_dim_scaled_schur,he]
  simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,hreal,zero_mul,
    mul_zero,sub_zero]
  rfl

theorem lowRankBell_scaled_logDet {z : Coord} (hz : z ∈ lowRankBellLimitFace)
    {σ : ℝ} (hσ : 0 < σ) (u : ℝ) (v : lowRankBellTransverse)
    (hD : (lowRankBellPTCompression (lowRankBellScaledCoordinates z σ u v)).PosDef)
    (hS : 0 < u - σ * lowRankBellSchurEnergy (lowRankBellScaledCoordinates z σ u v) v) :
    let q := lowRankBellScaledCoordinates z σ u v
    logDet (partialTranspose (affineState pauliBasis q)) =
      Real.log (lowRankBellPTCompression q).det.re + Real.log σ +
        Real.log (u - σ * lowRankBellSchurEnergy q v) := by
  dsimp only
  rw [logDet,lowRankBell_scaled_det_real hz σ u v hD,
    Real.log_mul (Complex.pos_iff.mp hD.det_pos).1.ne' (mul_pos hσ hS).ne',
    Real.log_mul hσ.ne' hS.ne']
  ring

#print axioms lowRankBell_pt_compression_pd_on_face
#print axioms lowRankBell_scaled_logDet
end Vienna08
