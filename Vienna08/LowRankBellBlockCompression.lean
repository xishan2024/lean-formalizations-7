module
public import Vienna08.LowRankBellBlockBasis

@[expose] public section
open Matrix Set
open scoped MatrixOrder ComplexOrder
namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

local notation "e0" => (Sum.inl () : LowRankBellIndex)
local notation "Q0" => (Matrix.single e0 e0 (1:ℂ))

@[simp] theorem lowRankBell_block_one : lowRankBellBlock (1 : Operator) = 1 := by
  unfold lowRankBellBlock
  rw [Matrix.mul_one,lowRankBell_change_star_mul]
  ext i j
  simp [Matrix.reindex_apply,Matrix.one_apply]

theorem lowRankBell_block_mul (A B : Operator) :
    lowRankBellBlock (A*B) = lowRankBellBlock A * lowRankBellBlock B := by
  change Matrix.reindexAlgEquiv ℂ ℂ lowRankBellBasisIndex.symm
      (lowRankBellChangeᴴ * (A*B) * lowRankBellChange) =
    Matrix.reindexAlgEquiv ℂ ℂ lowRankBellBasisIndex.symm
      (lowRankBellChangeᴴ * A * lowRankBellChange) *
    Matrix.reindexAlgEquiv ℂ ℂ lowRankBellBasisIndex.symm
      (lowRankBellChangeᴴ * B * lowRankBellChange)
  rw [← map_mul]
  congr 1
  calc
    _ = lowRankBellChangeᴴ * A * (lowRankBellChange * lowRankBellChangeᴴ) * B *
        lowRankBellChange := by rw [lowRankBell_change_mul_star,mul_one, Matrix.mul_assoc _ A B]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem lowRankBell_block_sub (A B : Operator) :
    lowRankBellBlock (A-B) = lowRankBellBlock A - lowRankBellBlock B := by
  unfold lowRankBellBlock
  rw [mul_sub,sub_mul]
  rfl

theorem lowRankBell_block_smul (s : ℝ) (A : Operator) :
    lowRankBellBlock (s • A) = s • lowRankBellBlock A := by
  unfold lowRankBellBlock
  rw [Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem lowRankBell_block_hermitian {A : Operator} (hA : A.IsHermitian) :
    (lowRankBellBlock A).IsHermitian := by
  have hh : (lowRankBellChangeᴴ * A * lowRankBellChange).IsHermitian :=
    by simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  exact hh.submatrix _

theorem lowRankBell_block_trace (A : Operator) : (lowRankBellBlock A).trace = A.trace := by
  have ht : (lowRankBellBlock A).trace =
      (lowRankBellChangeᴴ * A * lowRankBellChange).trace := by
    unfold Matrix.trace Matrix.diag lowRankBellBlock
    exact lowRankBellBasisIndex.sum_comp (fun i : Basis => (lowRankBellChangeᴴ*A*lowRankBellChange) i i)
  rw [ht,Matrix.trace_mul_comm,← Matrix.mul_assoc,lowRankBell_change_mul_star, one_mul]

theorem lowRankBell_block_scalar_re (A : Operator) :
    (lowRankBellBlock A e0 e0).re = (lowRankBellAntisymmetricProj*A).trace.re := by
  rw [← lowRankBell_block_trace (lowRankBellAntisymmetricProj*A),
    lowRankBell_block_mul, lowRankBell_block_projection,Matrix.trace_single_mul]
  simp

theorem lowRankBell_block_lower_compression (A : Operator) (j : Fin 3) :
    lowRankBellBlock ((1-lowRankBellAntisymmetricProj)*A*lowRankBellAntisymmetricProj) (Sum.inr j) e0 =
      lowRankBellBlock A (Sum.inr j) e0 := by
  rw [lowRankBell_block_mul,lowRankBell_block_mul,lowRankBell_block_sub,
    lowRankBell_block_one,lowRankBell_block_projection,Matrix.mul_single_apply_same, mul_one,
    sub_mul,one_mul,Matrix.sub_apply,Matrix.single_mul_apply_of_ne _ _ _ _ _ (by simp),sub_zero]

noncomputable abbrev lowRankBellPTBlock (q : Coord) := lowRankBellBlock (partialTranspose (affineState pauliBasis q))
noncomputable abbrev lowRankBellPTDirectionBlock (v : lowRankBellTransverse) :=
  lowRankBellBlock (partialTranspose
    (chartDirection pauliBasis ((v.1 : lowRankBellRadial.ker) : Coord)))

theorem lowRankBell_scaled_pt_fromBlocks {z : Coord} (hz : z ∈ lowRankBellLimitFace)
    (σ u : ℝ) (v : lowRankBellTransverse) :
    let q := lowRankBellScaledCoordinates z σ u v
    lowRankBellPTBlock q = Matrix.fromBlocks (Matrix.of (fun _ _ : Unit => ((σ*u:ℝ):ℂ)))
      ((σ:ℂ) • (lowRankBellPTDirectionBlock v).toBlocks₁₂)
      ((σ:ℂ) • (lowRankBellPTDirectionBlock v).toBlocks₂₁)
      (lowRankBellPTBlock q).toBlocks₂₂ := by
  let q := lowRankBellScaledCoordinates z σ u v
  let d := ((v.1 : lowRankBellRadial.ker) : Coord)
  let A := partialTranspose (affineState pauliBasis q)
  let W := partialTranspose (chartDirection pauliBasis d)
  let Q := lowRankBellAntisymmetricProj
  have H := lowRankBell_scaled_compressions hz σ u v
  have hC : (1-Q)*A*Q = σ • ((1-Q)*W*Q) := congrArg Prod.snd H.2
  have hAr : (lowRankBellBlock A e0 e0).re = σ*u := (lowRankBell_block_scalar_re A).trans H.1
  have hAh : (lowRankBellBlock A).IsHermitian := lowRankBell_block_hermitian
    (hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian (affinePauli_hermitian q)))
  have hWh : (lowRankBellBlock W).IsHermitian := lowRankBell_block_hermitian
    (hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian
      (hermitian_iff_matrix.mpr (chartDirection_isHermitian d))))
  have hLower (j : Fin 3) :
      lowRankBellBlock A (Sum.inr j) e0 = (σ:ℂ) * lowRankBellBlock W (Sum.inr j) e0 := by
    rw [← lowRankBell_block_lower_compression A j,hC,lowRankBell_block_smul]
    change σ • lowRankBellBlock ((1-Q)*W*Q) (Sum.inr j) e0 = _
    rw [lowRankBell_block_lower_compression W j, Complex.real_smul]
  have hUpper (j : Fin 3) :
      lowRankBellBlock A e0 (Sum.inr j) = (σ:ℂ) * lowRankBellBlock W e0 (Sum.inr j) := by
    have ha := congrFun (congrFun hAh.eq e0) (Sum.inr j)
    have hw := congrFun (congrFun hWh.eq e0) (Sum.inr j)
    change star (lowRankBellBlock A (Sum.inr j) e0) = _ at ha
    change star (lowRankBellBlock W (Sum.inr j) e0) = _ at hw
    rw [← ha,hLower,star_mul,← hw]
    simp [Complex.star_def,mul_comm]
  change lowRankBellBlock A = _
  ext (i|i) (j|j)
  · cases i; cases j
    change lowRankBellBlock A e0 e0 = ((σ*u:ℝ):ℂ)
    have ha := congrFun (congrFun hAh.eq e0) e0
    change star (lowRankBellBlock A e0 e0) = _ at ha
    apply Complex.ext
    · simpa using hAr
    · have hi := congrArg Complex.im ha
      simp [Complex.star_def] at hi
      simp only [Complex.ofReal_im]
      linarith
  · cases i
    exact hUpper j
  · cases j
    exact hLower i
  · rfl

#print axioms lowRankBell_scaled_pt_fromBlocks
end Vienna08
