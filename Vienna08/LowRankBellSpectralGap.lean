module
public import Vienna08.LowRankBellInterior

@[expose] public section
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 800000

theorem lowRank_density_eigenvalues_le_one {A : Operator} (hA : A.PosSemidef)
    (htr : A.trace = 1) (i : Basis) : hA.isHermitian.eigenvalues i ≤ 1 := by
  have hs : ∑ j : Basis, hA.isHermitian.eigenvalues j = 1 := by
    have h := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
    rw [htr,Complex.one_re,Complex.re_sum] at h
    change 1 = ∑ i : Basis, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ).re at h
    simpa only [Complex.ofReal_re] using h.symm
  rw [← hs]
  exact Finset.single_le_sum (fun k _ => hA.eigenvalues_nonneg k) (Finset.mem_univ i)

theorem lowRank_density_det_le_eigenvalue {A : Operator} (hA : A.PosSemidef)
    (htr : A.trace = 1) (i : Basis) : A.det.re ≤ hA.isHermitian.eigenvalues i := by
  let x := hA.isHermitian.eigenvalues
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  change (∏ j : Basis, (x j : ℂ)).re ≤ x i
  rw [← Complex.ofReal_prod Finset.univ x, Complex.ofReal_re]
  calc
    _ ≤ ∏ j : Basis, if j=i then x j else 1 := by
      apply Finset.prod_le_prod₀ (fun j _ => hA.eigenvalues_nonneg j)
      intro j _
      split_ifs
      · exact le_rfl
      · exact lowRank_density_eigenvalues_le_one hA htr j
    _ = _ := by simp [Finset.prod_ite_eq']

theorem lowRank_density_det_le_eigenvalue_pair {A : Operator} (hA : A.PosSemidef)
    (htr : A.trace = 1) {i j : Basis} (hij : i ≠ j) :
    A.det.re ≤ hA.isHermitian.eigenvalues i * hA.isHermitian.eigenvalues j := by
  let x := hA.isHermitian.eigenvalues
  let f := fun k : Basis => if k=i then x k else 1
  let g := fun k : Basis => if k=j then x k else 1
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  change (∏ k : Basis, (x k : ℂ)).re ≤ x i*x j
  rw [← Complex.ofReal_prod Finset.univ x, Complex.ofReal_re]
  calc
    _ ≤ ∏ k : Basis, f k*g k := by
      apply Finset.prod_le_prod₀ (fun k _ => hA.eigenvalues_nonneg k)
      intro k _
      by_cases hi : k=i <;> by_cases hj : k=j
      · exact False.elim (hij (hi.symm.trans hj))
      · simp [f,g,hi,hj,hij,Ne.symm hij,x]
      · simp [f,g,hi,hj,hij,Ne.symm hij,x]
      · simpa [f,g,hi,hj] using lowRank_density_eigenvalues_le_one hA htr k
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [f,g,Finset.prod_ite_eq']

theorem lowRank_min_eigenvalue_le_test_trace {A Q : Operator} (ha : A.PosSemidef)
    (hq : Q.PosSemidef) (hQtr : Q.trace=1) :
    ∃ i : Basis, ha.isHermitian.eigenvalues i ≤ (Q*A).trace.re := by
  let x := ha.isHermitian.eigenvalues
  let U := ha.isHermitian.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ Operator U
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset Basis) x Finset.univ_nonempty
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
  exact ⟨i,sub_nonneg.mp hh⟩

theorem lowRankBell_one_collapsing_pt_eigenvalue (y : Coord) (hy : y ∈ initialTiltBall)
    {t : ℝ} (ht : 1 ≤ t) :
    let ρ := lowRankBellInput
    let hρ : ρ.PosSemidef := lowRankSchmidtPure_psd (1/2) (1/2)
    let q := inverseTiltedPath hρ y t
    let B := partialTranspose (affineState pauliBasis q)
    ∃ hB : B.PosSemidef, ∃ i : Basis,
      hB.isHermitian.eigenvalues i ≤ 124/t ∧
      ∀ j : Basis, j ≠ i →
        Real.exp (Real.log (1/221184) - 241)/124 ≤ hB.isHermitian.eigenvalues j := by
  let hρ : lowRankBellInput.PosSemidef := lowRankSchmidtPure_psd (1/2) (1/2)
  let q := inverseTiltedPath hρ y t
  let B := partialTranspose (affineState pauliBasis q)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hq := (inverseTiltedPath_min hρ y t ht0.le).1
  have hB : B.PosSemidef := (positiveDefinite_iff_matrix.mp hq.2).posSemidef
  have htr : B.trace=1 := affinePauli_trace q
  obtain ⟨i,hi⟩ := lowRank_min_eigenvalue_le_test_trace hB lowRankBellAntisymmetricProj_psd
    lowRankBellAntisymmetric_trace
  have hleak := lowRankBell_exposed_face_leakage y hy ht0
  have hi' : hB.isHermitian.eigenvalues i ≤ 124/t := hi.trans hleak
  have hdet := (lowRankBell_path_det_interiors y hy ht).2
  refine ⟨hB,i,hi',?_⟩
  intro j hj
  have hpair := lowRank_density_det_le_eigenvalue_pair hB htr (Ne.symm hj)
  have hStep := hdet.trans (hpair.trans
    (mul_le_mul_of_nonneg_right hi' (hB.eigenvalues_nonneg j)))
  let L := Real.exp (Real.log (1/221184) - 241)
  change L/124 ≤ hB.isHermitian.eigenvalues j
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 124)).mpr
  have H := mul_le_mul_of_nonneg_right hStep ht0.le
  calc
    L = (L/t)*t := (div_mul_cancel₀ _ ht0.ne').symm
    _ ≤ ((124/t)*hB.isHermitian.eigenvalues j)*t := H
    _ = hB.isHermitian.eigenvalues j*124 := by
      rw [mul_comm (124/t),mul_assoc,div_mul_cancel₀ _ ht0.ne']

#print axioms lowRankBell_one_collapsing_pt_eigenvalue
end Vienna08
