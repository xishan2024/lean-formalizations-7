module
public import Vienna08.LowRankBellActualSchur

@[expose] public section
open Matrix Set
open scoped MatrixOrder ComplexOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

/-- A real-positive scalar Schur complement and a positive lower block
suffice for strictly positive definiteness of the full block. -/
theorem lowRank_posDef_one_dim_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ} (hD : D.PosDef) (B : Matrix Unit ι ℂ)
    (a : ℝ) (hS : 0 < a - ((B * D⁻¹ * Bᴴ) () ()).re) :
    (Matrix.fromBlocks (Matrix.of (fun _ _ : Unit => (a:ℂ))) B Bᴴ D).PosDef := by
  let A : Matrix Unit Unit ℂ := Matrix.of (fun _ _ : Unit => (a:ℂ))
  let S := A - B*D⁻¹*Bᴴ
  have hh : (B*D⁻¹*Bᴴ).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose _ hD.isHermitian.inv
  have hi : ((B*D⁻¹*Bᴴ) () ()).im = 0 := by
    have he := congrArg Complex.im (congrFun (congrFun hh.eq ()) ())
    change (star ((B*D⁻¹*Bᴴ) () ())).im = _ at he
    simp at he
    linarith
  have hpos : (0:ℂ) < S () () := Complex.pos_iff.mpr ⟨by simpa [S,A] using hS, by simp [S,A,hi]⟩
  have hPSD : S.PosSemidef := by
    have hE : S = Matrix.diagonal (fun _ : Unit => S () ()) := by
      ext i j
      cases i; cases j
      simp
    rw [hE,Matrix.posSemidef_diagonal_iff]
    exact fun _ => hpos.le
  let inst : Invertible D := Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit)
  letI := inst
  have hPSDfull := (Matrix.PosDef.fromBlocks₂₂ A B hD).mpr hPSD
  have hdet : (Matrix.fromBlocks A B Bᴴ D).det ≠ 0 := by
    rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv]
    change D.det * S.det ≠ 0
    rw [show S.det = S () () from Matrix.det_unique _]
    exact mul_ne_zero hD.det_pos.ne' hpos.ne'
  exact (Matrix.posDef_iff_posSemidef_and_mulVec_injective).mpr
    ⟨hPSDfull,Matrix.mulVec_injective_of_det_ne_zero hdet⟩

theorem lowRankBell_block_pd_iff (A : Operator) : (lowRankBellBlock A).PosDef ↔ A.PosDef := by
  refine ⟨?_,lowRankBell_block_pd⟩
  intro h
  have h' := h.submatrix lowRankBellBasisIndex.symm.injective
  have hc : lowRankBellChangeᴴ * A * lowRankBellChange =
      (lowRankBellBlock A).submatrix lowRankBellBasisIndex.symm lowRankBellBasisIndex.symm := by
    ext i j
    simp [lowRankBellBlock,Matrix.reindex_apply]
  rw [← hc] at h'
  have hU : IsUnit lowRankBellChange := ⟨⟨_, _, lowRankBell_change_mul_star, lowRankBell_change_star_mul⟩, rfl⟩
  exact hU.posDef_star_left_conjugate_iff.mp h'

theorem lowRankBell_scaled_pt_pd {z : Coord} (hz : z ∈ lowRankBellLimitFace)
    {σ : ℝ} (hσ : 0 < σ) (u : ℝ) (v : lowRankBellTransverse)
    (hD : (lowRankBellPTCompression (lowRankBellScaledCoordinates z σ u v)).PosDef)
    (hS : 0 < u - σ * lowRankBellSchurEnergy (lowRankBellScaledCoordinates z σ u v) v) :
    (partialTranspose (affineState pauliBasis (lowRankBellScaledCoordinates z σ u v))).PosDef := by
  let w := ((v.1 : lowRankBellRadial.ker) : Coord)
  let V := lowRankBellPTDirectionBlock v
  let B := V.toBlocks₁₂
  let q := lowRankBellScaledCoordinates z σ u v
  let D := lowRankBellPTCompression q
  have hh : V.IsHermitian := lowRankBell_block_hermitian
    (hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian
      (hermitian_iff_matrix.mpr (chartDirection_isHermitian w))))
  have hB : Bᴴ = V.toBlocks₂₁ := by
    ext i j
    exact congrFun (congrFun hh.eq (Sum.inr i)) (Sum.inl j)
  apply (lowRankBell_block_pd_iff _).mp
  change (lowRankBellPTBlock q).PosDef
  rw [lowRankBell_scaled_pt_fromBlocks hz σ u v]
  change (Matrix.fromBlocks (Matrix.of (fun _ _ : Unit => ((σ*u:ℝ):ℂ)))
    ((σ:ℂ) • B) ((σ:ℂ) • V.toBlocks₂₁) D).PosDef
  rw [← hB]
  have hBc : (((σ:ℂ) • B)ᴴ) = (σ:ℂ) • Bᴴ := by
    rw [Matrix.conjTranspose_smul]
    simp
  rw [← hBc]
  apply lowRank_posDef_one_dim_schur hD ((σ:ℂ) • B) (σ*u)
  rw [hBc,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,Matrix.smul_apply]
  simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hp : 0 < σ*(u-σ*((B*D⁻¹*Bᴴ) () ()).re) :=
    mul_pos hσ (by rw [hB]; exact hS)
  convert hp using 1 <;> ring

#print axioms lowRankBell_scaled_pt_pd
end Vienna08
