module
public import Vienna08.LowRankBellScaledCoordinates
public import Vienna08.LowRankBellSchur
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
open Matrix
namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

abbrev LowRankBellIndex := Unit ⊕ Fin 3

def lowRankBellBasisIndexFun : LowRankBellIndex → Basis
  | Sum.inl _ => (0,1)
  | Sum.inr j => if j=0 then (0,0) else if j=1 then (1,0) else (1,1)

noncomputable def lowRankBellBasisIndex : LowRankBellIndex ≃ Basis :=
  Equiv.ofBijective lowRankBellBasisIndexFun (by decide)

noncomputable def lowRankBellChange : Operator :=
  Matrix.of (fun i j =>
    if j = (0,1) then lowRankBellAntisymmetricVec i
    else if j = (1,0) then
      if i=(0,1) ∨ i=(1,0) then (Real.sqrt (1/2) : ℂ) else 0
    else (1 : Operator) i j)

private theorem lowRankBell_sqrt_mul : ((Real.sqrt (1/2) : ℝ) : ℂ) *
    ((Real.sqrt (1/2) : ℝ) : ℂ) = 1/2 := by
  rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num)]
  norm_num

theorem lowRankBell_change_star_mul : lowRankBellChangeᴴ * lowRankBellChange = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [lowRankBellChange,lowRankBellAntisymmetricVec,Fintype.sum_prod_type,Fin.sum_univ_two,
      Matrix.mul_apply,Matrix.one_apply,Matrix.conjTranspose_apply,Complex.star_def,
      Complex.conj_ofReal,lowRankBell_sqrt_mul] <;>
    simp only [← pow_two,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] <;> norm_num

theorem lowRankBell_change_mul_star : lowRankBellChange * lowRankBellChangeᴴ = 1 :=
  mul_eq_one_comm.mp lowRankBell_change_star_mul

noncomputable def lowRankBellBlock : Operator → Matrix LowRankBellIndex LowRankBellIndex ℂ :=
  fun M => Matrix.reindex lowRankBellBasisIndex.symm lowRankBellBasisIndex.symm
    (lowRankBellChangeᴴ * M * lowRankBellChange)

theorem lowRankBell_block_det (M : Operator) : (lowRankBellBlock M).det = M.det := by
  unfold lowRankBellBlock
  rw [Matrix.det_reindex_self]
  calc
    _ = M.det * (lowRankBellChangeᴴ * lowRankBellChange).det := by simp only [Matrix.det_mul]; ring
    _ = _ := by rw [lowRankBell_change_star_mul,Matrix.det_one,mul_one]

/-- The original antisymmetric projection is the first coordinate
projection after the explicit unitary basis change. -/
theorem lowRankBell_block_projection :
    lowRankBellBlock lowRankBellAntisymmetricProj =
      Matrix.single (Sum.inl ()) (Sum.inl ()) 1 := by
  have hQ : lowRankBellAntisymmetricProj =
      lowRankBellChange * Matrix.single (0,1) (0,1) 1 * lowRankBellChangeᴴ := by
    ext i j
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    rw [Finset.sum_eq_single (0,1)]
    · simp [lowRankBellAntisymmetricProj,Matrix.vecMulVec,lowRankBellChange,
        Matrix.conjTranspose_apply, Pi.star_apply]
    · intro j' _ hj'
      rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hj',mul_zero]
    · simp
  unfold lowRankBellBlock
  rw [hQ]
  have hh : lowRankBellChangeᴴ *
      (lowRankBellChange * Matrix.single (0,1) (0,1) 1 * lowRankBellChangeᴴ) * lowRankBellChange =
      Matrix.single (0,1) (0,1) 1 := by
    calc
      _ = (lowRankBellChangeᴴ * lowRankBellChange) * Matrix.single (0,1) (0,1) 1 *
          (lowRankBellChangeᴴ * lowRankBellChange) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [lowRankBell_change_star_mul,one_mul,mul_one]
  rw [hh]
  ext (i|i) (j|j) <;> simp [Matrix.reindex_apply, lowRankBellBasisIndex, lowRankBellBasisIndexFun,
    Matrix.single_apply]
  all_goals try fin_cases i <;> try fin_cases j <;> norm_num

#print axioms lowRankBell_block_det
#print axioms lowRankBell_block_projection
end Vienna08
