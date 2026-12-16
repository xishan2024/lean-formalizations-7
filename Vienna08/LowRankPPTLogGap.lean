module
public import Vienna08.LowRankFlatPPTSupport

@[expose] public section
open Matrix Set
open scoped ComplexOrder MatrixOrder ENNReal

namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 750000

noncomputable def lowRankSpectralMap {ρ : Operator} (hρ : ρ.PosSemidef) :=
  Unitary.conjStarAlgAut ℂ Operator hρ.isHermitian.eigenvectorUnitary

noncomputable def lowRankSupportWeight (x : ℝ) : ℝ := if x = 0 then 0 else 1

noncomputable def lowRankSupport {ρ : Operator} (hρ : ρ.PosSemidef) : Operator :=
  lowRankSpectralMap hρ (Matrix.diagonal fun i =>
    (lowRankSupportWeight (hρ.isHermitian.eigenvalues i) : ℂ))

noncomputable def lowRankSelfEntropy {ρ : Operator} (hρ : ρ.PosSemidef) : ℝ :=
  ∑ i, -Real.log (hρ.isHermitian.eigenvalues i) * hρ.isHermitian.eigenvalues i

theorem lowRank_support_projector_and_factor {ρ : Operator} (hρ : ρ.PosSemidef) :
    let P := lowRankSupport hρ
    P.IsHermitian ∧ P * P = P ∧ ∃ D : Operator, ρ * D = P := by
  let F := lowRankSpectralMap hρ
  let x := hρ.isHermitian.eigenvalues
  let D : Operator := diagonal (fun i => (x i : ℂ))
  let J : Operator := diagonal (fun i => (lowRankSupportWeight (x i) : ℂ))
  let D' : Operator := diagonal (fun i => ((x i)⁻¹ : ℝ))
  have hFD : F D = ρ := hρ.isHermitian.spectral_theorem.symm
  have hJp : J.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    by_cases hi : x i = 0 <;> simp [lowRankSupportWeight,hi]
  have hJ : J*J=J := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i : 1
    by_cases hi : x i = 0 <;> simp [lowRankSupportWeight,hi]
  have hDJ : D*D'=J := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i : 1
    by_cases hi : x i = 0
    · simp [hi,lowRankSupportWeight]
    · have hcz : (x i : ℂ) ≠ 0 := by exact_mod_cast hi
      simp [lowRankSupportWeight,hi,Complex.ofReal_inv,hcz]
  change (F J).IsHermitian ∧ F J * F J = F J ∧ _
  refine ⟨?_,by rw [← map_mul F, hJ], F D',?_⟩
  · unfold F lowRankSpectralMap
    rw [Unitary.conjStarAlgAut_apply]
    exact (hJp.mul_mul_conjTranspose_same _).isHermitian
  · calc
      ρ * F D' = F D * F D' := congrArg (fun X => X * F D') hFD.symm
      _ = F J := by rw [← map_mul F, hDJ]

theorem lowRank_spectral_weighted_trace {ρ : Operator} (hρ : ρ.PosSemidef)
    (f : Basis → ℝ) (X : Operator) :
    let F := lowRankSpectralMap hρ
    (F (Matrix.diagonal (fun i => (f i : ℂ))) * X).trace.re =
      ∑ i, f i * ((F.symm X) i i).re := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let D : Operator := Matrix.diagonal (fun i => (f i : ℂ))
  change (Unitary.conjStarAlgAut ℂ Operator U D * X).trace.re =
    ∑ i, f i * (((Unitary.conjStarAlgAut ℂ Operator U).symm X) i i).re
  have he : (Unitary.conjStarAlgAut ℂ Operator U).symm X = (U : Operator)ᴴ * X * U := by
    simp only [Unitary.conjStarAlgAut_symm, Unitary.conjStarAlgAut_apply,
      Unitary.coe_star, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [he, Unitary.conjStarAlgAut_apply]
  have ht : ((U : Operator) * D * (U : Operator)ᴴ * X).trace =
      (D * ((U : Operator)ᴴ * X * (U : Operator))).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (U : Operator)]
    congr 1
    simp only [Matrix.mul_assoc]
  simp only [star_eq_conjTranspose]
  rw [ht]
  simp only [Matrix.trace, Matrix.diag, D, Matrix.diagonal_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem lowRank_tangent_support_nonflat {ρ : Operator} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    lowRankSelfEntropy hρ + ((1-lowRankSupport hρ) * affineState pauliBasis q).trace.re ≤
      entropyObjective ρ q := by
  let F := lowRankSpectralMap hρ
  let x := hρ.isHermitian.eigenvalues
  let d := fun i => lowRankSupportWeight (x i)
  let A := affineState pauliBasis q
  let L := resolventLog A
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hρ' : F (Matrix.diagonal fun i => (x i : ℂ)) = ρ :=
    hρ.isHermitian.spectral_theorem.symm
  have hterm (i : Basis) : x i * ((F.symm L) i i).re ≤
      Real.log (x i) * x i - x i + d i * ((F.symm A) i i).re := by
    by_cases hi : x i = 0
    · simp [d,lowRankSupportWeight,hi]
    have hp : 0 < x i := lt_of_le_of_ne (hρ.eigenvalues_nonneg i) (fun hz => hi hz.symm)
    have H := matrix_log_tangent_psd hA hp
    have hp' : (F.symm (((Real.log (x i) - 1 : ℝ) : ℂ) • (1 : Operator) +
        (((x i)⁻¹ : ℝ) : ℂ) • A - L)).PosSemidef := by
      change ((Unitary.conjStarAlgAut ℂ Operator hρ.isHermitian.eigenvectorUnitary).symm _).PosSemidef
      rw [Unitary.conjStarAlgAut_symm, Unitary.conjStarAlgAut_apply]
      exact H.mul_mul_conjTranspose_same _
    have hh := (Complex.nonneg_iff.mp (Matrix.PosSemidef.diag_nonneg (i := i) hp')).1
    simp only [map_sub, map_add, map_one, map_smul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, Complex.sub_re,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, zero_mul, sub_zero, mul_one] at hh
    have hs := mul_nonneg hp.le hh
    have him : x i * (x i)⁻¹ = 1 := mul_inv_cancel₀ hi
    simp only [d, lowRankSupportWeight, if_neg hi, one_mul]
    nlinarith only [hs, mul_assoc (x i) ((x i)⁻¹) ((F.symm A) i i).re, him,
      show x i * ((x i)⁻¹ * ((F.symm A) i i).re) = ((F.symm A) i i).re by rw [← mul_assoc,him,one_mul]]
  have ht := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset Basis)) => hterm i)
  have hX : (ρ*L).trace.re = ∑ i, x i * ((F.symm L) i i).re := by
    rw [← hρ']
    exact lowRank_spectral_weighted_trace hρ x L
  have hY : (lowRankSupport hρ * A).trace.re = ∑ i, d i * ((F.symm A) i i).re :=
    lowRank_spectral_weighted_trace hρ d A
  have hs : ∑ i, x i = 1 := by
    have H := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [htr, Complex.one_re, Complex.re_sum] at H
    exact (by simpa [x] using H.symm)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at ht
  rw [← hX, ← hY, hs] at ht
  change lowRankSelfEntropy hρ + ((1-lowRankSupport hρ)*A).trace.re ≤ -(ρ*L).trace.re
  have htrA : A.trace = 1 := affinePauli_trace q
  rw [Matrix.sub_mul,one_mul,Matrix.trace_sub,htrA,Complex.sub_re,Complex.one_re]
  unfold lowRankSelfEntropy
  simp only [neg_mul,Finset.sum_neg_distrib]
  change -(∑ i, Real.log (x i)*x i) + (1 - (lowRankSupport hρ*A).trace.re) ≤ _
  linarith only [ht]

theorem lowRank_extendedEntropy_self {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ pptPauliDomain) (he : affineState pauliBasis q = ρ) :
    extendedEntropyObjective ρ q = (lowRankSelfEntropy hρ : EReal) := by
  let hA := hermitian_iff_matrix.mp (affinePauli_hermitian q)
  let A := affineState pauliBasis q
  let U := hA.eigenvectorUnitary
  let d := hA.eigenvalues
  have hdiag : (U : Operator)ᴴ * ρ * (U : Operator) =
      diagonal (fun i => (d i : ℂ)) := by
    rw [← he]
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    change (U : Operator)ᴴ * A * (U : Operator) = diagonal (RCLike.ofReal ∘ d)
    simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using h
  have hz (i : Basis) (hi : d i = 0) : (((U : Operator)ᴴ * ρ * (U : Operator) : Operator) i i).re = 0 := by
    rw [hdiag, Matrix.diagonal_apply_eq,Complex.ofReal_re,hi]
  rw [extendedEntropy_finite_of_zero_kernel_weights hρ hq.1 hA hz]
  apply congrArg (fun z : ℝ => (z : EReal))
  change (∑ i, -Real.log (d i) * (((U : Operator)ᴴ * ρ * (U : Operator)) i i).re) = _
  rw [hdiag]
  simp only [Matrix.diagonal_apply_eq,Complex.ofReal_re]
  subst ρ
  rfl

theorem inverseTiltedPath_PPT_supportLeakage {ρ : Operator} (hPPT : isPPT ρ)
    (y : Coord) (hy : y ∈ initialTiltBall) {t : ℝ} (ht : 0 < t) :
    let hρ := positiveSemidefinite_iff_matrix.mp hPPT.1.1
    ((1-lowRankSupport hρ) * affineState pauliBasis (inverseTiltedPath hρ y t)).trace.re ≤ 248/t := by
  let hρ := positiveSemidefinite_iff_matrix.mp hPPT.1.1
  let q := pauliCoordinates ρ
  have he : affineState pauliBasis q = ρ := affinePauli_reconstruct hPPT.1.1.1 hPPT.1.2
  have hq : q ∈ pptPauliDomain := by
    change isPPT (affineState pauliBasis q)
    rwa [he]
  have h1 := lowRank_tangent_support_nonflat hρ hPPT.1.2 (inverseTiltedPath_min hρ y t ht.le).1
  have h2 := inverseTiltedPath_gap_uniform hρ hq (lowRank_extendedEntropy_self hρ hq he) ht hy
  linarith only [h1,h2]

#print axioms inverseTiltedPath_PPT_supportLeakage
end Vienna08
