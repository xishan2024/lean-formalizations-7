module
public import Vienna08.LowRankBellSchurPosDef

@[expose] public section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

theorem lowRankBell_block_injective : Function.Injective lowRankBellBlock := by
  intro A B hab
  unfold lowRankBellBlock at hab
  have hh := (Matrix.reindex lowRankBellBasisIndex.symm lowRankBellBasisIndex.symm).injective hab
  have he := congrArg (fun M : Operator => lowRankBellChange * M * lowRankBellChangeᴴ) hh
  change lowRankBellChange * (lowRankBellChangeᴴ * A * lowRankBellChange) * lowRankBellChangeᴴ =
    lowRankBellChange * (lowRankBellChangeᴴ * B * lowRankBellChange) * lowRankBellChangeᴴ at he
  simpa only [← Matrix.mul_assoc,lowRankBell_change_mul_star,one_mul,mul_one,
    show A*lowRankBellChange*lowRankBellChangeᴴ=A by rw [Matrix.mul_assoc,lowRankBell_change_mul_star,mul_one],
    show B*lowRankBellChange*lowRankBellChangeᴴ=B by rw [Matrix.mul_assoc,lowRankBell_change_mul_star,mul_one]] using he

theorem lowRankBell_block_cross_zero_iff (W : Operator) :
    (1-lowRankBellAntisymmetricProj) * W * lowRankBellAntisymmetricProj = 0 ↔
      (lowRankBellBlock W).toBlocks₂₁ = 0 := by
  let Q := lowRankBellAntisymmetricProj
  let e : LowRankBellIndex := Sum.inl ()
  constructor
  · intro he
    ext i j
    cases j
    change lowRankBellBlock W (Sum.inr i) e = 0
    rw [← lowRankBell_block_lower_compression W i]
    change lowRankBellBlock ((1-Q)*W*Q) (Sum.inr i) e = 0
    rw [he]
    simp [lowRankBellBlock]
  · intro he
    apply lowRankBell_block_injective
    have h0 : lowRankBellBlock (0 : Operator)=0 := by simp [lowRankBellBlock]
    rw [h0,lowRankBell_block_mul,lowRankBell_block_mul,lowRankBell_block_sub,
      lowRankBell_block_one,lowRankBell_block_projection]
    ext (i|i) (j|j)
    · cases i; cases j
      rw [Matrix.mul_single_apply_same,mul_one,sub_mul,one_mul,Matrix.sub_apply,
        Matrix.single_mul_apply_same,one_mul,sub_self,Matrix.zero_apply]
    · cases i
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ (by simp),Matrix.zero_apply]
    · cases j
      rw [Matrix.mul_single_apply_same,mul_one,sub_mul,one_mul,Matrix.sub_apply,
        Matrix.single_mul_apply_of_ne _ _ _ _ _ (by simp),sub_zero,Matrix.zero_apply]
      exact congrFun (congrFun he i) ()
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ (by simp),Matrix.zero_apply]

theorem lowRankBell_schurEnergy_nonneg_and_zero {q : Coord}
    (hD : (lowRankBellPTCompression q).PosDef) (v : lowRankBellTransverse) :
    0 ≤ lowRankBellSchurEnergy q v ∧
      (lowRankBellSchurEnergy q v = 0 ↔ (lowRankBellPTDirectionBlock v).toBlocks₂₁ = 0) := by
  let D := lowRankBellPTCompression q
  let V := lowRankBellPTDirectionBlock v
  let C := V.toBlocks₂₁
  let x : Fin 3 → ℂ := fun j => C j ()
  have hV : V.IsHermitian := lowRankBell_block_hermitian
    (hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian
      (hermitian_iff_matrix.mpr (chartDirection_isHermitian ((v.1 : lowRankBellRadial.ker) : Coord)))))
  have hB : V.toBlocks₁₂ = Cᴴ := by
    ext i j
    exact (congrFun (congrFun hV.eq (Sum.inl i)) (Sum.inr j)).symm
  have hr : lowRankBellSchurEnergy q v = (star x ⬝ᵥ (D⁻¹ *ᵥ x)).re := by
    unfold lowRankBellSchurEnergy
    change ((V.toBlocks₁₂*D⁻¹*C) () ()).re = _
    rw [hB,Matrix.mul_assoc]
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,x,Matrix.mulVec,dotProduct]
  have hz : x = 0 ↔ C = 0 := by
    constructor
    · intro h
      ext i j
      cases j
      exact congrFun h i
    · intro h
      funext i
      exact congrFun (congrFun h i) ()
  rw [hr]
  constructor
  · exact (Complex.nonneg_iff.mp (hD.inv.posSemidef.dotProduct_mulVec_nonneg x)).1
  · rw [← hz]
    constructor
    · intro h
      by_contra h'
      exact (Complex.pos_iff.mp (hD.inv.dotProduct_mulVec_pos h')).1.ne' h
    · intro h
      simp [h]

#print axioms lowRankBell_block_cross_zero_iff
#print axioms lowRankBell_schurEnergy_nonneg_and_zero
end Vienna08
