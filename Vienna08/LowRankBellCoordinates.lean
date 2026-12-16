module
public import Vienna08.LowRankBellFaceCenter
public import Mathlib.LinearAlgebra.Projection

@[expose] public section
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 900000

private theorem lowRank_partialTranspose_add (A B : Operator) :
    partialTranspose (A+B) = partialTranspose A + partialTranspose B := rfl

private theorem lowRank_partialTranspose_smul (a : ℝ) (A : Operator) :
    partialTranspose (a • A) = a • partialTranspose A := rfl

noncomputable def lowRankBellRadial : Coord →ₗ[ℝ] ℝ where
  toFun v := (lowRankBellAntisymmetricProj *
    partialTranspose (chartDirection pauliBasis v)).trace.re
  map_add' v w := by
    rw [chartDirection_add_real,lowRank_partialTranspose_add,mul_add,Matrix.trace_add,Complex.add_re]
  map_smul' r v := by
    rw [chartDirection_smul_real,lowRank_partialTranspose_smul,Matrix.mul_smul,Matrix.trace_smul]
    simp [Complex.real_smul,smul_eq_mul]

noncomputable def lowRankBellCross : Coord →ₗ[ℝ] Operator × Operator where
  toFun v :=
    ((1-lowRankBellInput) * chartDirection pauliBasis v * lowRankBellInput,
      (1-lowRankBellAntisymmetricProj) * partialTranspose (chartDirection pauliBasis v) *
        lowRankBellAntisymmetricProj)
  map_add' v w := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,chartDirection_add_real,lowRank_partialTranspose_add,
      mul_add,add_mul]
  map_smul' r v := by
    apply Prod.ext <;> simp only [RingHom.id_apply,Prod.fst_smul,Prod.snd_smul,
      chartDirection_smul_real,lowRank_partialTranspose_smul,Matrix.mul_smul,Matrix.smul_mul]
    all_goals rfl

noncomputable def lowRankBellRadialVector : Coord :=
  (-4 : ℝ) • pauliCoordinates (lowRankBellReg 0)

theorem lowRankBellRadialVector_action :
    lowRankBellRadial lowRankBellRadialVector = 1 ∧ lowRankBellCross lowRankBellRadialVector = 0 := by
  let P := lowRankBellInput
  let Q := lowRankBellAntisymmetricProj
  let q₀ := pauliCoordinates (lowRankBellReg 0)
  have hP : P.PosSemidef := lowRankSchmidtPure_psd _ _
  have hA : (lowRankBellReg 0).PosSemidef := by
    have h : lowRankBellReg 0 = (1/6 : ℂ) • (1 : Operator) + (1/3 : ℂ) • P := by
      norm_num [lowRankBellReg,P]
    rw [h]
    exact (Matrix.PosSemidef.one.smul (show 0 ≤ (1/6 : ℂ) by norm_num [Complex.nonneg_iff])).add
      (hP.smul (show 0 ≤ (1/3 : ℂ) by norm_num [Complex.nonneg_iff]))
  have he : affineState pauliBasis q₀ = lowRankBellReg 0 :=
    affinePauli_reconstruct (hermitian_iff_matrix.mpr hA.isHermitian) (lowRankBellReg_trace 0)
  have hA₀ : affineState pauliBasis (0 : Coord) = (1/4 : ℂ) • (1 : Operator) := by
    rw [affineState_eq_mixed_add_sum]
    simp only [Pi.zero_apply,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,add_zero,
      maximallyMixed_eq_smul_one]
  have hD : chartDirection pauliBasis lowRankBellRadialVector =
      (1/3 : ℂ) • (1 : Operator) - (4/3 : ℂ) • P := by
    change chartDirection pauliBasis ((-4:ℝ) • q₀) = _
    rw [chartDirection_smul_real,chartDirection_eq_sub_affine,he,hA₀]
    have hReg : lowRankBellReg 0 = (1/6 : ℂ) • (1 : Operator) + (1/3 : ℂ) • P := by
      norm_num [lowRankBellReg,P]
    rw [hReg]
    ext i j
    simp [Complex.real_smul,Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,smul_eq_mul]
    ring
  have hPT1 : partialTranspose (1 : Operator) = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h₁ : i = k <;> by_cases h₂ : j = l <;>
      simp [partialTranspose,Matrix.one_apply,Prod.mk.injEq,h₁,h₂,eq_comm]
  have hT : partialTranspose (chartDirection pauliBasis lowRankBellRadialVector) =
      (-1/3 : ℂ) • (1 : Operator) + (4/3 : ℂ) • Q := by
    rw [hD]
    have ht : partialTranspose ((1/3 : ℂ) • (1 : Operator) - (4/3 : ℂ) • P) =
        (1/3 : ℂ) • partialTranspose (1 : Operator) -
          (4/3 : ℂ) • partialTranspose P := rfl
    rw [ht,hPT1]
    have hPTP : partialTranspose P = (1/2 : ℂ) • (1 : Operator) - Q := lowRankBell_pt_input
    rw [hPTP,smul_sub,smul_smul]
    module
  have hQQ : Q*Q=Q := lowRankBellAntisymmetric_idem
  have hPP : P*P=P := lowRankBellInput_idem
  have hQtr : Q.trace=1 := lowRankBellAntisymmetric_trace
  constructor
  · change (Q * partialTranspose (chartDirection pauliBasis lowRankBellRadialVector)).trace.re = 1
    rw [hT,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,hQQ, ← add_smul,
      Matrix.trace_smul,hQtr,smul_eq_mul,mul_one]
    norm_num
  · change ((1-P) * chartDirection pauliBasis lowRankBellRadialVector * P,
      (1-Q) * partialTranspose (chartDirection pauliBasis lowRankBellRadialVector) * Q) = (0,0)
    rw [hT,hD]
    have hp : (1-P)*P=0 := by rw [sub_mul,one_mul,hPP,sub_self]
    have hq : (1-Q)*Q=0 := by rw [sub_mul,one_mul,hQQ,sub_self]
    simp only [mul_add,mul_sub,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,hp,hq,
      Matrix.mul_assoc, hPP, hQQ, smul_zero,sub_zero,zero_add,add_zero]

noncomputable def lowRankBellRadialSplit : Coord ≃ₗ[ℝ] ℝ × lowRankBellRadial.ker where
  toFun v := (lowRankBellRadial v,
    ⟨v - (lowRankBellRadial v) • lowRankBellRadialVector,by
      simp [LinearMap.mem_ker, lowRankBellRadialVector_action.1]⟩)
  invFun w := w.1 • lowRankBellRadialVector + w.2
  left_inv v := by dsimp; abel
  right_inv w := by
    rcases w with ⟨r,w⟩
    have hw := LinearMap.mem_ker.mp w.property
    apply Prod.ext
    · simp [hw,lowRankBellRadialVector_action.1]
    · apply Subtype.ext
      simp [hw,lowRankBellRadialVector_action.1,add_sub_cancel_left]
  map_add' v w := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      change (v+w) - lowRankBellRadial (v+w) • lowRankBellRadialVector =
        (v - lowRankBellRadial v • lowRankBellRadialVector) +
          (w - lowRankBellRadial w • lowRankBellRadialVector)
      simp only [map_add,add_smul]
      abel
  map_smul' r v := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      change r • v - lowRankBellRadial (r • v) • lowRankBellRadialVector =
        r • (v - lowRankBellRadial v • lowRankBellRadialVector)
      simp only [map_smul,smul_sub,smul_smul,smul_eq_mul]

noncomputable def lowRankBellTangential : Submodule ℝ lowRankBellRadial.ker :=
  (lowRankBellCross.comp lowRankBellRadial.ker.subtype).ker

noncomputable def lowRankBellTransverse : Submodule ℝ lowRankBellRadial.ker :=
  (Submodule.exists_isCompl lowRankBellTangential).choose

theorem lowRankBellTangential_compl : IsCompl lowRankBellTangential lowRankBellTransverse :=
  (Submodule.exists_isCompl lowRankBellTangential).choose_spec

theorem lowRankBellTransverse_cross_injective :
    Function.Injective (fun w : lowRankBellTransverse => lowRankBellCross ((w.1 : lowRankBellRadial.ker) : Coord)) := by
  intro a b hab
  let d := a - b
  have hd : (d : lowRankBellRadial.ker) ∈ lowRankBellTangential := by
    change (lowRankBellCross.comp lowRankBellRadial.ker.subtype) (d : lowRankBellRadial.ker) = 0
    change lowRankBellCross (((a.1 : lowRankBellRadial.ker) : Coord) -
      ((b.1 : lowRankBellRadial.ker) : Coord)) = 0
    change lowRankBellCross (((a.1 : lowRankBellRadial.ker) : Coord)) =
      lowRankBellCross (((b.1 : lowRankBellRadial.ker) : Coord)) at hab
    rw [map_sub, hab,sub_self]
  have hD : (d : lowRankBellRadial.ker) = 0 :=
    Submodule.disjoint_def.mp lowRankBellTangential_compl.disjoint _ hd d.property
  exact sub_eq_zero.mp (Subtype.ext hD)

#print axioms lowRankBellRadialVector_action
#print axioms lowRankBellTransverse_cross_injective
end Vienna08
