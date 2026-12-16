module
public import Vienna08.TiltedGap

@[expose] public section

open Matrix Set
open scoped ComplexOrder MatrixOrder ENNReal

namespace Vienna08

theorem scalar_log_tangent_upper (s x : ℝ) (hs : 0 < s) (hx : 0 < x) :
    Real.log x ≤ Real.log s - 1 + x / s := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hs)
  rw [Real.log_div hx.ne' hs.ne'] at h
  linarith

theorem matrix_log_tangent_psd {A : Operator} (hA : A.PosDef) {s : ℝ} (hs : 0 < s) :
    (((Real.log s - 1 : ℝ) : ℂ) • (1 : Operator) + ((s⁻¹ : ℝ) : ℂ) • A -
      resolventLog A).PosSemidef := by
  let U := hA.isHermitian.eigenvectorUnitary
  let x := hA.isHermitian.eigenvalues
  let D : Operator := Matrix.diagonal (fun i => (x i : ℂ))
  let J : Operator := Matrix.diagonal (fun i => (Real.log (x i) : ℂ))
  let F := Unitary.conjStarAlgAut ℂ Operator U
  have hfA : F D = A := hA.isHermitian.spectral_theorem.symm
  have hfJ : F J = resolventLog A := (resolventLog_eq_cfc hA).symm
  rw [← hfJ, ← hfA, ← map_smul F, ← map_one F, ← map_smul F, ← map_add F, ← map_sub F]
  have he : (((Real.log s - 1 : ℝ) : ℂ) • (1 : Operator) + ((s⁻¹ : ℝ) : ℂ) • D - J) =
      Matrix.diagonal (fun i => ((Real.log s - 1 + x i / s : ℝ) : ℂ) - (Real.log (x i) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [D,J,Matrix.one_apply,Matrix.diagonal_apply,hij,div_eq_mul_inv,mul_comm]
  have hd : (Matrix.diagonal (fun i => ((Real.log s - 1 + x i / s : ℝ) : ℂ) -
      (Real.log (x i) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨by
      simpa using sub_nonneg.mpr (scalar_log_tangent_upper s (x i) hs (hA.eigenvalues_pos i)),
      by simp⟩
  rw [he]
  change (Unitary.conjStarAlgAut ℂ Operator U _).PosSemidef
  rw [Unitary.conjStarAlgAut_apply]
  exact hd.mul_mul_conjTranspose_same _


theorem entropyObjective_tangent_support_bound {ρ : Operator} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) {q : Coord} (hq : q ∈ strictDomain pauliBasis)
    {s : ℝ} (hs : 0 < s) :
    1 - Real.log s - ((ρ * affineState pauliBasis q).trace.re / s) ≤ entropyObjective ρ q := by
  have h := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hρ
    (matrix_log_tangent_psd (positiveDefinite_iff_matrix.mp hq.1) hs))).1
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,htr,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,zero_mul,
    sub_zero,mul_one,Complex.add_re,Complex.sub_re] at h
  unfold entropyObjective traceLog
  linarith only [h,show ((ρ * affineState pauliBasis q).trace.re / s) =
    s⁻¹ * ((ρ * affineState pauliBasis q).trace.re) by rw [div_eq_mul_inv,mul_comm]]


theorem inverseTiltedPath_supportLeakage_bound {ρ P : Operator}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    {s : ℝ} (hs : 0 < s) (hscale : ρ = ((s : ℝ) : ℂ) • P)
    {q₀ : Coord} (hq₀ : q₀ ∈ pptPauliDomain)
    (hvalue : extendedEntropyObjective ρ q₀ = ((-Real.log s : ℝ) : EReal))
    (y : Coord) (hy : y ∈ initialTiltBall) {t : ℝ} (ht : 0 < t) :
    (((1-P) * affineState pauliBasis (inverseTiltedPath hρ y t)).trace).re ≤ 248/t := by
  let q := inverseTiltedPath hρ y t
  have hq := (inverseTiltedPath_min hρ y t ht.le).1
  have h₁ := entropyObjective_tangent_support_bound hρ htr hq hs
  have h₂ := inverseTiltedPath_gap_uniform hρ hq₀ hvalue ht hy
  have hscale' : ((ρ * affineState pauliBasis q).trace.re / s) =
      (P * affineState pauliBasis q).trace.re := by
    rw [hscale, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      mul_comm s, mul_div_cancel_right₀ _ hs.ne']
  have htrace : (affineState pauliBasis q).trace = 1 := affinePauli_trace q
  change (((1-P) * affineState pauliBasis q).trace).re ≤ 248/t
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,htrace,Complex.sub_re,Complex.one_re]
  rw [hscale'] at h₁
  linarith only [h₁,h₂]


theorem extendedEntropy_self_of_flat_spectrum {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ pptPauliDomain) (he : affineState pauliBasis q = ρ)
    {s : ℝ} (hflat : ∀ i, hρ.isHermitian.eigenvalues i = 0 ∨
      hρ.isHermitian.eigenvalues i = s) :
    extendedEntropyObjective ρ q = ((-Real.log s : ℝ) : EReal) := by
  let hA := hermitian_iff_matrix.mp (affinePauli_hermitian q)
  let A := affineState pauliBasis q
  let U := hA.eigenvectorUnitary
  let d := hA.eigenvalues
  have hd : ∀ i, d i = 0 ∨ d i = s := by
    intro i
    subst ρ
    exact hflat i
  have hdiag : (U : Operator)ᴴ * ρ * (U : Operator) =
      diagonal (fun i => (d i : ℂ)) := by
    rw [← he]
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    change (U : Operator)ᴴ * A * (U : Operator) = diagonal (RCLike.ofReal ∘ d)
    simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using h
  have hz (i : Basis) (hi : d i = 0) : (((U : Operator)ᴴ * ρ * (U : Operator) : Operator) i i).re = 0 := by
    rw [hdiag, Matrix.diagonal_apply_eq,Complex.ofReal_re,hi]
  have h := extendedEntropy_finite_of_zero_kernel_weights hρ hq.1 hA hz
  rw [h]
  apply congrArg (fun z : ℝ => (z : EReal))
  change (∑ i, -Real.log (d i) * (((U : Operator)ᴴ * ρ * (U : Operator)) i i).re) = _
  rw [hdiag]
  simp only [Matrix.diagonal_apply_eq,Complex.ofReal_re]
  have hterm (i : Basis) : -Real.log (d i) * d i = -Real.log s * d i := by
    rcases hd i with hi|hi <;> simp [hi]
  simp_rw [hterm,← Finset.mul_sum]
  have ht : ∑ i, d i = 1 := by
    have H := congrArg Complex.re hA.trace_eq_sum_eigenvalues
    have heT : (affineState pauliBasis q).trace = 1 := affinePauli_trace q
    rw [heT,Complex.one_re,Complex.re_sum] at H
    change 1 = ∑ i, ((d i : ℝ) : ℂ).re at H
    simpa only [Complex.ofReal_re] using H.symm
  rw [ht,mul_one]


theorem inverseTiltedPath_flatPPT_supportLeakage {ρ P : Operator}
    (hPPT : isPPT ρ) {s : ℝ} (hs : 0 < s) (hscale : ρ = (s : ℂ) • P)
    (hflat : ∀ i,
      (positiveSemidefinite_iff_matrix.mp hPPT.1.1).isHermitian.eigenvalues i = 0 ∨
      (positiveSemidefinite_iff_matrix.mp hPPT.1.1).isHermitian.eigenvalues i = s)
    (y : Coord) (hy : y ∈ initialTiltBall) {t : ℝ} (ht : 0 < t) :
    let hρ := positiveSemidefinite_iff_matrix.mp hPPT.1.1
    (((1-P) * affineState pauliBasis (inverseTiltedPath hρ y t)).trace).re ≤ 248/t := by
  let q := pauliCoordinates ρ
  have hqEq : affineState pauliBasis q = ρ := affinePauli_reconstruct hPPT.1.1.1 hPPT.1.2
  have hq : q ∈ pptPauliDomain := by
    change isPPT (affineState pauliBasis q)
    rwa [hqEq]
  let hρ := positiveSemidefinite_iff_matrix.mp hPPT.1.1
  exact inverseTiltedPath_supportLeakage_bound hρ hPPT.1.2 hs hscale hq
    (extendedEntropy_self_of_flat_spectrum hρ hq hqEq hflat) y hy ht

end Vienna08
