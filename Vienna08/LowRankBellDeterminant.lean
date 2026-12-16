module
public import Vienna08.LowRankBellFace
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

theorem lowRank_density_det_re_le_test_trace {A Q : Operator} (ha : A.PosSemidef)
    (htr : A.trace=1) (hq : Q.PosSemidef) (hQtr : Q.trace=1) :
    A.det.re ≤ (Q*A).trace.re := by
  let x := ha.isHermitian.eigenvalues
  let U := ha.isHermitian.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ Operator U
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset Basis) x Finset.univ_nonempty
  have hsum : ∑ j : Basis, x j = 1 := by
    have h := congrArg Complex.re ha.isHermitian.trace_eq_sum_eigenvalues
    rw [htr,Complex.one_re,Complex.re_sum] at h
    simpa [x] using h.symm
  have hle (j : Basis) : x j ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => ha.eigenvalues_nonneg k) (Finset.mem_univ j)
  have hp : A.det.re ≤ x i := by
    rw [ha.isHermitian.det_eq_prod_eigenvalues]
    change (∏ j : Basis, (x j : ℂ)).re ≤ x i
    rw [← Complex.ofReal_prod Finset.univ x, Complex.ofReal_re]
    calc
      _ ≤ ∏ j : Basis, if j=i then x j else 1 := by
        apply Finset.prod_le_prod₀ (fun j _ => ha.eigenvalues_nonneg j)
        intro j _
        split_ifs
        · exact le_rfl
        · exact hle j
      _ = _ := by simp [Finset.prod_ite_eq']
  let D : Operator := diagonal fun j => (x j : ℂ)
  have hFD : F D = A := ha.isHermitian.spectral_theorem.symm
  have hb : (A - (x i : ℂ) • (1 : Operator)).PosSemidef := by
    rw [← hFD, ← map_one F, ← map_smul F, ← map_sub F, Unitary.conjStarAlgAut_apply]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    have hh : D - (x i : ℂ) • (1 : Operator) =
        diagonal (fun j => ((x j-x i : ℝ) : ℂ)) := by
      ext j k
      by_cases hjk : j=k <;> simp [D,Matrix.diagonal_apply,Matrix.one_apply,hjk]
    rw [hh,Matrix.posSemidef_diagonal_iff]
    intro j
    exact_mod_cast sub_nonneg.mpr (hmin j (Finset.mem_univ j))
  have hh := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hq hb)).1
  rw [mul_sub,Matrix.mul_smul,mul_one,Matrix.trace_sub,Matrix.trace_smul,hQtr,smul_eq_mul,mul_one,
    Complex.sub_re,Complex.ofReal_re] at hh
  exact hp.trans (sub_nonneg.mp hh)

theorem lowRank_density_det_re_le_one {A : Operator} (ha : A.PosSemidef) (htr : A.trace=1) :
    A.det.re ≤ 1 := by
  let x := ha.isHermitian.eigenvalues
  have hsum : ∑ j : Basis, x j = 1 := by
    have h := congrArg Complex.re ha.isHermitian.trace_eq_sum_eigenvalues
    rw [htr,Complex.one_re,Complex.re_sum] at h
    simpa [x] using h.symm
  rw [ha.isHermitian.det_eq_prod_eigenvalues]
  change (∏ j : Basis, (x j : ℂ)).re ≤ 1
  rw [← Complex.ofReal_prod Finset.univ x, Complex.ofReal_re]
  calc
    _ ≤ ∏ _j : Basis, (1 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun j _ => ha.eigenvalues_nonneg j)
      intro j _
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => ha.eigenvalues_nonneg k) (Finset.mem_univ j)
    _ = _ := by simp

theorem lowRank_det_affine_rank_one (ψ : Basis → ℂ)
    (htr : (Matrix.vecMulVec ψ (star ψ)).trace = 1) (c d : ℂ) (hc : c ≠ 0) :
    (c • (1 : Operator) + d • Matrix.vecMulVec ψ (star ψ)).det = c^3 * (c+d) := by
  let P := Matrix.vecMulVec ψ (star ψ)
  have he : c • (1 : Operator) + d • P = c • ((1 : Operator) + (d/c) • P) := by
    rw [smul_add,smul_smul,div_eq_mul_inv,mul_comm c,mul_assoc,inv_mul_cancel₀ hc,mul_one]
  have hP : (d/c) • P = replicateCol Unit ((d/c) • ψ) * replicateRow Unit (star ψ) := by
    rw [← Matrix.vecMulVec_eq Unit, Matrix.smul_vecMulVec]
  have hψ : star ψ ⬝ᵥ ((d/c) • ψ) = d/c := by
    have hh := htr
    rw [Matrix.trace_vecMulVec, dotProduct_comm] at hh
    rw [dotProduct_smul, hh]
    simp
  change (c • (1 : Operator) + d • P).det = _
  rw [he,Matrix.det_smul,hP,Matrix.det_one_add_replicateCol_mul_replicateRow,hψ]
  norm_num [Basis,Qubit]
  field_simp <;> ring

theorem lowRankBellAntisymmetric_trace : lowRankBellAntisymmetricProj.trace = 1 := by
  unfold lowRankBellAntisymmetricProj lowRankBellAntisymmetricVec
  rw [Matrix.trace_vecMulVec]
  have hy := Real.mul_self_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  generalize Real.sqrt (1/2 : ℝ) = w at hy ⊢
  have hc : (w : ℂ) * (w : ℂ) = 1/2 := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal hy
  norm_num [dotProduct,Basis,Qubit,Fintype.sum_prod_type,Fin.sum_univ_two,
    Pi.star_apply,Complex.star_def]
  linear_combination 2*hc

theorem lowRankBell_PT_det_upper (y : Coord) (hy : y ∈ initialTiltBall)
    {t : ℝ} (ht : 0 < t) :
    let hρ := lowRankSchmidtPure_psd (1/2) (1/2)
    (partialTranspose (affineState pauliBasis (inverseTiltedPath hρ y t))).det.re ≤ 124/t := by
  let hρ := lowRankSchmidtPure_psd (1/2) (1/2)
  let q := inverseTiltedPath hρ y t
  let B := partialTranspose (affineState pauliBasis q)
  have hq := (inverseTiltedPath_min hρ y t ht.le).1
  have hB : B.PosDef := positiveDefinite_iff_matrix.mp hq.2
  have hTr : B.trace = 1 := affinePauli_trace q
  exact (lowRank_density_det_re_le_test_trace hB.posSemidef hTr
    lowRankBellAntisymmetricProj_psd lowRankBellAntisymmetric_trace).trans
    (lowRankBell_exposed_face_leakage y hy ht)

#print axioms lowRankBell_PT_det_upper
end Vienna08
