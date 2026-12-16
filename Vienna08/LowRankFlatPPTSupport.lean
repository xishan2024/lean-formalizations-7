module
public import Vienna08.LowRankSupportBarrier
public import Vienna08.LowRankPairedCoercivity

@[expose] public section

open Matrix Set Filter
open scoped ComplexOrder MatrixOrder Topology

namespace Vienna08

theorem lowRank_flat_support_projector {ρ P : Operator} (hρ : ρ.PosSemidef)
    {s : ℝ} (hs : 0 < s) (hp : ρ = (s : ℂ) • P)
    (hf : ∀ i, hρ.isHermitian.eigenvalues i = 0 ∨ hρ.isHermitian.eigenvalues i = s) :
    P.IsHermitian ∧ P * P = P := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let D : Operator := Matrix.diagonal (fun i => ((hρ.isHermitian.eigenvalues i / s : ℝ) : ℂ))
  let F := Unitary.conjStarAlgAut ℂ Operator U
  have he : (s : ℂ) • D = Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [D, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      exact_mod_cast (by field_simp : s * (hρ.isHermitian.eigenvalues i / s) = _)
    · simp [D, Matrix.diagonal_apply_ne _ hij, hij]
  have hFD : F D = P := by
    have H : (s : ℂ) • F D = (s : ℂ) • P := by
      rw [← map_smul F, he, ← hp]
      exact hρ.isHermitian.spectral_theorem.symm
    have hc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    exact (smul_right_inj hc).mp H
  have hd : D.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast div_nonneg (hρ.eigenvalues_nonneg i) hs.le
  have hI : D * D = D := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rcases hf i with hz | hz <;> simp [hz, hs.ne']
  constructor
  · rw [← hFD, Unitary.conjStarAlgAut_apply]
    exact (hd.mul_mul_conjTranspose_same _).isHermitian
  · rw [← hFD, ← map_mul F, hI]

theorem lowRank_trace_psd_zero_mul {A B : Operator} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hz : (A * B).trace.re = 0) : A * B = 0 := by
  let R := CFC.sqrt A
  let S := CFC.sqrt B
  have hR : R.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hS : S.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hRR : R * R = A := by simpa only [R, pow_two] using CFC.sq_sqrt A hA.nonneg
  have hSS : S * S = B := by simpa only [S, pow_two] using CFC.sq_sqrt B hB.nonneg
  have htr : ((R*S)ᴴ*(R*S)).trace = (A * B).trace := by
    rw [Matrix.conjTranspose_mul, hR.isHermitian.eq, hS.isHermitian.eq]
    calc
      _ = (S * A * S).trace := by rw [← hRR]; congr 1; noncomm_ring
      _ = _ := by rw [Matrix.trace_mul_comm (S*A) S, ← Matrix.mul_assoc, hSS, Matrix.trace_mul_comm]
  have hz' : (A * B).trace = 0 := Complex.ext hz
    (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hA hB)).2.symm
  have hRS := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (htr.trans hz')
  calc
    _ = R * (R * S) * S := by rw [← hRR, ← hSS]; noncomm_ring
    _ = 0 := by simp [hRS]

set_option maxHeartbeats 750000 in
theorem lowRank_trace_psd_test_detect {Q V : Operator} (hQ : Q.IsHermitian)
    (hQQ : Q * Q = Q) (hV : V.IsHermitian) (hQV : Q * V = V)
    (htr : V.trace = 0) (hn : V ≠ 0) :
    ∃ B : Operator, B.PosSemidef ∧ (Q-B).PosSemidef ∧ 0 < (B * V).trace.re := by
  have hVQ : V * Q = V := by
    have H := congrArg Matrix.conjTranspose hQV
    simpa only [Matrix.conjTranspose_mul, hQ.eq, hV.eq] using H
  have hp : (V * V).PosSemidef := by
    simpa only [hV.eq] using Matrix.posSemidef_conjTranspose_mul_self V
  have htrp : 0 < (V * V).trace.re := by
    have hz : (V * V).trace ≠ 0 := by
      intro hz
      apply hn
      exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by simpa only [hV.eq] using hz)
    exact (Complex.pos_iff.mp (lt_of_le_of_ne hp.trace_nonneg hz.symm)).1
  let dv := hV.eigenvalues
  let m := 1 + ∑ i, |dv i|
  let g := (2*m)⁻¹
  have hm : 0 < m := by
    dsimp [m]
    have h := Finset.sum_nonneg (s := (Finset.univ : Finset Basis)) (fun i _ => abs_nonneg (dv i))
    linarith
  have hg : 0 < g := inv_pos.mpr (by positivity)
  have hbound (i : Basis) : |dv i| ≤ m := by
    have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset Basis)) => abs_nonneg (dv j)) (Finset.mem_univ i)
    dsimp [m]
    linarith
  have hShift (e : ℝ) (he : |e| ≤ 1) : (((m : ℝ) : ℂ) • (1 : Operator) +
      (e : ℂ) • V).PosSemidef := by
    let F := Unitary.conjStarAlgAut ℂ Operator hV.eigenvectorUnitary
    let D : Operator := Matrix.diagonal (fun i => (dv i : ℂ))
    have hFD : F D = V := hV.spectral_theorem.symm
    rw [← hFD, ← map_one F, ← map_smul F, ← map_smul F, ← map_add F,
      Unitary.conjStarAlgAut_apply]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    have hx : (m : ℂ) • (1 : Operator) + (e : ℂ) • D =
        Matrix.diagonal (fun i => ((m+e*dv i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [D, Matrix.diagonal_apply, Matrix.one_apply, hij]
    rw [hx, Matrix.posSemidef_diagonal_iff]
    intro i
    have hh : |e*dv i| ≤ m := by
      rw [abs_mul]
      calc
        _ ≤ 1 * |dv i| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
        _ ≤ _ := by simpa using hbound i
    exact_mod_cast (by linarith [(abs_le.mp hh).1] : 0 ≤ m + e*dv i)
  have hpos (e : ℝ) (he : |e| ≤ 1) : ((g : ℂ) • ((m : ℂ) • Q + (e : ℂ) • V)).PosSemidef := by
    have h := ((hShift e he).conjTranspose_mul_mul_same Q).smul (show 0 ≤ (g : ℂ) from Complex.nonneg_iff.mpr ⟨hg.le, by simp⟩)
    rw [hQ.eq] at h
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hQQ, hQV, hVQ] using h
  let B := (g : ℂ) • ((m : ℂ) • Q + V)
  have hB : B.PosSemidef := by simpa [B] using hpos 1 (by norm_num)
  have ht : (g : ℂ) * (m : ℂ) = (1/2 : ℂ) := by
    have hr : g * m = (1/2 : ℝ) := by dsimp [g]; field_simp
    simpa using congrArg Complex.ofReal hr
  have hQB : Q-B = (g : ℂ) • ((m : ℂ) • Q + (-1 : ℂ) • V) := by
    ext i j
    change Q i j - (g : ℂ) * ((m : ℂ) * Q i j + V i j) =
      (g : ℂ) * ((m : ℂ) * Q i j + (-1 : ℂ) * V i j)
    linear_combination (-2 * Q i j) * ht
  refine ⟨B,hB,?_,?_⟩
  · rw [hQB]
    simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hpos (-1) (by norm_num)
  · change 0 < (((g : ℂ) • ((m : ℂ) • Q + V)) * V).trace.re
    simp only [Matrix.smul_mul, Matrix.add_mul, hQV, Matrix.trace_smul, Matrix.trace_add,
      htr, smul_zero, zero_add]
    change 0 < ((g : ℂ) * (V * V).trace).re
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_pos hg htrp


set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
theorem lowRank_flat_support_nondegenerate {ρ P : Operator} (hρ : ρ.PosSemidef)
    {s : ℝ} (hs : 0 < s) (hp : ρ = (s : ℂ) • P)
    (hf : ∀ i, hρ.isHermitian.eigenvalues i = 0 ∨ hρ.isHermitian.eigenvalues i = s)
    {q : Coord} (hq : q ∈ pptPauliDomain) {v : Coord} (hv : v ≠ 0)
    {u : ℝ} (hu : u ∈ Icc (1/4 : ℝ) (1/2))
    (hL : ((1-P) * affineState pauliBasis q).trace.re = 0)
    (hE : entropyCurvatureKernel ρ ((q,v),u) = 0) :
    ∃ B : Operator, B.PosSemidef ∧ (1-P-B).PosSemidef ∧
      0 < (B * chartDirection pauliBasis v).trace.re := by
  obtain ⟨hP, hPP⟩ := lowRank_flat_support_projector hρ hs hp hf
  let Q : Operator := 1-P
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  let M := logSegment A u
  let R := M⁻¹
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hQQ : Q*Q=Q := by
    dsimp [Q]
    simp only [sub_mul, mul_sub, mul_one, one_mul, hPP]
    abel
  have hQpsd : Q.PosSemidef := by
    simpa only [hQ.eq,hQQ] using Matrix.posSemidef_conjTranspose_mul_self Q
  have hA := positiveSemidefinite_iff_matrix.mp hq.1.1
  have hQA : Q * A = 0 := lowRank_trace_psd_zero_mul hQpsd hA hL
  have hAH : A.IsHermitian := hA.isHermitian
  have hAQ : A * Q = 0 := by
    have H := congrArg Matrix.conjTranspose hQA
    simpa only [Matrix.conjTranspose_mul, hQ.eq, hAH.eq,
      Matrix.conjTranspose_zero] using H
  have hAP : A * P = A := by
    change A * (1-P) = 0 at hAQ
    rw [mul_sub, mul_one, sub_eq_zero] at hAQ
    exact hAQ.symm
  have hPA : P * A = A := by
    change (1-P) * A = 0 at hQA
    rw [sub_mul, one_mul, sub_eq_zero] at hQA
    exact hQA.symm
  have hM : M.PosDef := logSegment_posDef_psd hA (by linarith [hu.1]) (by linarith [hu.2])
  have hR : R.PosDef := hM.inv
  have hmR : M * R = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  have hRm : R * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  have hMP : M * P = P * M := by
    dsimp [M, logSegment]
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hAP,hPA]
  have hV : V.IsHermitian := chartDirection_isHermitian v
  have h0 : (ρ * (R * V * R * V * R)).trace.re = 0 := by
    change (2*u) * (ρ * (R * V * R * V * R)).trace.re = 0 at hE
    exact (mul_eq_zero.mp hE).resolve_left (by linarith [hu.1])
  have hann := resolventEnergy_zero_implies_annihilation hρ hR hV h0
  have hanP : V * R * P = 0 := by
    have hx : (s : ℂ) • (V*R*P) = 0 := by simpa only [hp, Matrix.mul_smul] using hann
    exact (smul_eq_zero.mp hx).resolve_left (by exact_mod_cast hs.ne')
  have hvP : V * P = 0 := calc
    _ = V * (R * M) * P := by rw [hRm, mul_one]
    _ = V * (R * (M * P)) := by simp only [Matrix.mul_assoc]
    _ = (V * R * P) * M := by rw [hMP]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hanP, zero_mul]
  have hPV : P * V = 0 := by
    have H := congrArg Matrix.conjTranspose hvP
    simpa only [Matrix.conjTranspose_mul, hV.eq, hP.eq, Matrix.conjTranspose_zero] using H
  exact lowRank_trace_psd_test_detect hQ hQQ hV
    (by change (1-P)*V = V; rw [sub_mul, one_mul, hPV, sub_zero]) (chartDirection_trace_zero v)
    (chartDirection_ne_zero hv)

#print axioms lowRank_flat_support_nondegenerate

end Vienna08
