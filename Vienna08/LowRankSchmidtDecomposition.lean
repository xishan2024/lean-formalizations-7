module
public import Vienna08.LowRankLocalUnitaryReconstruction

@[expose] public section
open Matrix Set
open scoped ComplexOrder Kronecker

namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

abbrev LowRankCoefficientMatrix := Matrix Qubit Qubit ℂ

def lowRankCoefficientMatrix (ψ : Basis → ℂ) : LowRankCoefficientMatrix :=
  fun i j => ψ (i,j)

theorem lowRank_unitary_conj_pure (U : unitary Operator) (ψ : Basis → ℂ) :
    lowRankUnitaryConj U (Matrix.vecMulVec ψ (star ψ)) =
      Matrix.vecMulVec ((U : Operator) *ᵥ ψ) (star ((U : Operator) *ᵥ ψ)) := by
  unfold lowRankUnitaryConj
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  funext i
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_eq_conjTranspose,
    Matrix.conjTranspose_apply, star_sum, star_mul]

theorem lowRank_localTensor_schmidtVec (U V : LowRankQubitUnitary) (a b : ℝ) :
    lowRankCoefficientMatrix (((lowRankLocalTensorUnitary U V : unitary Operator) : Operator) *ᵥ
      lowRankSchmidtVec a b) =
      (U : LowRankCoefficientMatrix) *
        diagonal (fun i : Qubit => (Real.sqrt (if i=0 then a else b) : ℂ)) *
        (V : LowRankCoefficientMatrix)ᵀ := by
  ext i j
  simp only [lowRankCoefficientMatrix, lowRankLocalTensorUnitary, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, lowRankSchmidtVec, Matrix.kronecker_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Qubit]
  norm_num
  ring

theorem lowRank_pure_trace_gram (ψ : Basis → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).trace =
      (lowRankCoefficientMatrix ψ * (lowRankCoefficientMatrix ψ)ᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply, lowRankCoefficientMatrix]

theorem lowRank_pure_schmidt_of_invertible (ψ : Basis → ℂ)
    (htr : (Matrix.vecMulVec ψ (star ψ)).trace = 1)
    (hX : IsUnit (lowRankCoefficientMatrix ψ)) :
    ∃ (U V : LowRankQubitUnitary) (a b : ℝ), 0 < a ∧ 0 < b ∧ a+b=1 ∧
      Matrix.vecMulVec ψ (star ψ) =
        lowRankUnitaryConj (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure a b) := by
  let X := lowRankCoefficientMatrix ψ
  let A := X*Xᴴ
  have hA : A.PosDef := by
    have hI := Matrix.mulVec_injective_iff_isUnit.mpr
      (show IsUnit Xᴴ from hX.star)
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_one] using
      (Matrix.PosDef.one : (1 : LowRankCoefficientMatrix).PosDef).conjTranspose_mul_mul_same hI
  let s := hA.isHermitian.eigenvalues
  let U := hA.isHermitian.eigenvectorUnitary
  let Δ : LowRankCoefficientMatrix := diagonal fun i => (s i : ℂ)
  let D : LowRankCoefficientMatrix := diagonal fun i => (Real.sqrt (s i) : ℂ)
  let E : LowRankCoefficientMatrix := diagonal fun i => ((Real.sqrt (s i) : ℂ)⁻¹)
  have hD : D * D = Δ := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_pos i).le
  have hE : E * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (hA.eigenvalues_pos i)).ne')
  have hE' : D * E = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (hA.eigenvalues_pos i)).ne')
  have hEh : Eᴴ = E := by
    unfold E
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp [Complex.star_def, map_inv₀]
  have hSpectrum : (U : LowRankCoefficientMatrix) * Δ * (U : LowRankCoefficientMatrix)ᴴ = A := by
    have ht := hA.isHermitian.spectral_theorem.symm
    rw [Unitary.conjStarAlgAut_apply] at ht
    exact ht
  have hUU : (U : LowRankCoefficientMatrix)ᴴ * U = 1 := U.property.1
  have hUU' : (U : LowRankCoefficientMatrix) * (U : LowRankCoefficientMatrix)ᴴ = 1 := U.property.2
  let R := E * (U : LowRankCoefficientMatrix)ᴴ * X
  have hR : R * Rᴴ = 1 := calc
    _ = E*((U : LowRankCoefficientMatrix)ᴴ*A*U)*E := by
      dsimp [R,A]
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hEh]
      noncomm_ring
    _ = E*Δ*E := by
      rw [← hSpectrum]
      calc
        _ = E*(((U : LowRankCoefficientMatrix)ᴴ*U) * Δ * ((U : LowRankCoefficientMatrix)ᴴ*U))*E := by
          noncomm_ring
        _ = _ := by rw [hUU,one_mul,mul_one]
    _ = 1 := by rw [← hD, ← Matrix.mul_assoc E, hE,one_mul,hE']
  let W : LowRankQubitUnitary := ⟨R,Matrix.mem_unitaryGroup_iff.mpr hR⟩
  let V : LowRankQubitUnitary := Matrix.UnitaryGroup.transpose W
  have ht : (V : LowRankCoefficientMatrix)ᵀ = R := by simp [V,W,Matrix.UnitaryGroup.transpose]
  have hS : (U : LowRankCoefficientMatrix) * D * R = X := calc
    _ = (U : LowRankCoefficientMatrix) * (D*E) * (U : LowRankCoefficientMatrix)ᴴ * X := by
      dsimp [R]
      noncomm_ring
    _ = X := by rw [hE',mul_one,hUU',one_mul]
  have hs : s 0 + s 1 = 1 := by
    have htr' : A.trace = 1 := (lowRank_pure_trace_gram ψ).symm.trans htr
    have hh := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
    rw [htr',Complex.one_re,Complex.re_sum] at hh
    simpa [s,Qubit,Fin.sum_univ_two] using hh.symm
  have hDia : (diagonal fun i : Qubit => (Real.sqrt (if i=0 then s 0 else s 1) : ℂ)) = D := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have hf : ((lowRankLocalTensorUnitary U V : unitary Operator) : Operator) *ᵥ
      lowRankSchmidtVec (s 0) (s 1) = ψ := by
    have hK := lowRank_localTensor_schmidtVec U V (s 0) (s 1)
    rw [hDia,ht,hS] at hK
    funext ⟨i,j⟩
    exact congrArg (fun M : LowRankCoefficientMatrix => M i j) hK
  refine ⟨U,V,s 0,s 1,hA.eigenvalues_pos 0,hA.eigenvalues_pos 1,hs,?_⟩
  unfold lowRankSchmidtPure
  rw [lowRank_unitary_conj_pure,hf]

#print axioms lowRank_pure_schmidt_of_invertible
end Vienna08
