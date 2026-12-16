module
public import Vienna08.LowRankSchmidtLimit

@[expose] public section
open Matrix Set Filter
open scoped ComplexOrder Topology

namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 750000

noncomputable def lowRankSchmidtQ : Operator :=
  diagonal (fun i => if i = (0,1) ∨ i = (1,0) then (1 : ℂ) else 0)

theorem lowRankSchmidtQ_psd : lowRankSchmidtQ.PosSemidef := by
  unfold lowRankSchmidtQ
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  split_ifs <;> simp

theorem lowRankSchmidtQ_idem : lowRankSchmidtQ * lowRankSchmidtQ = lowRankSchmidtQ := by
  unfold lowRankSchmidtQ
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

theorem lowRankSchmidtQ_trace (A : Operator) :
    (lowRankSchmidtQ * A).trace.re = lowRankSchmidtComplementMass A := by
  unfold lowRankSchmidtQ lowRankSchmidtComplementMass
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
  norm_num [Basis,Qubit,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem lowRankSchmidtComplementMass_pt (A : Operator) :
    lowRankSchmidtComplementMass (partialTranspose A) = lowRankSchmidtComplementMass A := rfl

theorem lowRankSchmidt_face_diagonal {A : Operator} (hA : isPPT A)
    (hz : lowRankSchmidtComplementMass A = 0) :
    A = lowRankSchmidtDiagonal (A (0,0) (0,0)).re (A (1,1) (1,1)).re := by
  have hp := positiveSemidefinite_iff_matrix.mp hA.1.1
  have ht := positiveSemidefinite_iff_matrix.mp hA.2
  have ha : lowRankSchmidtQ * A = 0 := lowRank_trace_psd_zero_mul lowRankSchmidtQ_psd hp
    (by rw [lowRankSchmidtQ_trace,hz])
  have hb : lowRankSchmidtQ * partialTranspose A = 0 :=
    lowRank_trace_psd_zero_mul lowRankSchmidtQ_psd ht
      (by rw [lowRankSchmidtQ_trace,lowRankSchmidtComplementMass_pt,hz])
  have hzrow {B : Operator} (hB : lowRankSchmidtQ * B = 0) (i j : Basis)
      (hi : i = (0,1) ∨ i = (1,0)) : B i j = 0 := by
    have h := congrArg (fun D : Operator => D i j) hB
    simpa only [lowRankSchmidtQ,Matrix.diagonal_mul,if_pos hi,one_mul,Matrix.zero_apply] using h
  have hcrow (i j : Basis) (hj : j = (0,1) ∨ j = (1,0)) : A i j = 0 := by
    rw [← star_star (A i j), ← hp.isHermitian.apply i j, hzrow ha j i hj, star_zero]
    simp
  have hcross₁ : A (0,0) (1,1) = 0 := hzrow hb (0,1) (1,0) (.inl rfl)
  have hcross₂ : A (1,1) (0,0) = 0 := hzrow hb (1,0) (0,1) (.inr rfl)
  have hdiag (i : Basis) : A i i = ((A i i).re : ℂ) :=
    Complex.ext (by simp) (by
      rw [Complex.ofReal_im]
      exact (Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))).2.symm)
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    first
    | (rw [hzrow ha _ _ (by decide)]; norm_num [lowRankSchmidtDiagonal,lowRankSchmidtSpectrum,Matrix.diagonal_apply])
    | (rw [hcrow _ _ (by decide)]; norm_num [lowRankSchmidtDiagonal,lowRankSchmidtSpectrum,Matrix.diagonal_apply])
    | (rw [hcross₁]; norm_num [lowRankSchmidtDiagonal,lowRankSchmidtSpectrum,Matrix.diagonal_apply])
    | (rw [hcross₂]; norm_num [lowRankSchmidtDiagonal,lowRankSchmidtSpectrum,Matrix.diagonal_apply])
    | (norm_num [lowRankSchmidtDiagonal,lowRankSchmidtSpectrum,Matrix.diagonal_apply]; first | exact hcross₁ | exact hcross₂ | apply hdiag)

#print axioms lowRankSchmidt_face_diagonal
end Vienna08
