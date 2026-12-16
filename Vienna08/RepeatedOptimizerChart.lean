module

public import Vienna08.OptimizerCornerSign
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Matrix Set
open scoped ComplexOrder

namespace Vienna08
set_option maxHeartbeats 1000000

theorem repeated_optimum_manuscript_chart {u : ℝ} (hu : RepeatedParameter u)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (repeatedSpectrumFamily u)) pptPauliDomain q) :
    ∃ x s : ℝ, 0 < x ∧ x^2+s^2 < 1 ∧ affineState pauliBasis q = rho x 0 x s := by
  let A := affineState pauliBasis q
  have hρ := positiveDefinite_iff_matrix.mp (repeatedSpectrumFamily_positiveDefinite hu)
  have htρ : (repeatedSpectrumFamily u).trace = 1 := (repeatedSpectrumFamily_density hu).2
  have hent : ¬ isPPT (repeatedSpectrumFamily u) := by
    intro h
    exact rho_partialTranspose_notPSD (1/4) 0 (1/2) u (by norm_num) (by norm_num) h.2
  have hA : A.PosDef := (fullrank_nonPPT_optimum_boundary hρ htρ hent hq hmin).1
  have hp : (-1 : ℝ) < 1/4 := by norm_num
  have hv : (0 : ℝ) < 1/2 := by norm_num
  have hreal (i j : Basis) : A i j = ((A i j).re : ℂ) := by
    have h := rho_optimum_entry_is_real hρ hq hmin i j
    apply Complex.ext
    · simp
    · exact h.trans (Complex.ofReal_im _).symm
  have hmid : A (0,1) (0,1) = A (1,0) (1,0) :=
    rho_zeroDelta_optimum_equal_middle hρ hq hmin
  have hsym : A (1,1) (0,0) = A (0,0) (1,1) :=
    congrArg (fun X : Operator => X (0,0) (1,1))
      (entropy_optimum_fixed_transpose hρ (rho_symmetric (1/4) 0 (1/2) u) hq hmin)
  let a := (A (0,0) (0,0)).re
  let b := (A (0,1) (0,1)).re
  let d := (A (1,1) (1,1)).re
  let c := (A (0,0) (1,1)).re
  have ha : 0 < a := (Complex.lt_def.mp (hA.diag_pos (i := (0,0)))).1
  have hb : 0 < b := (Complex.lt_def.mp (hA.diag_pos (i := (0,1)))).1
  have hd : 0 < d := (Complex.lt_def.mp (hA.diag_pos (i := (1,1)))).1
  have hc : 0 < c := rho_optimum_corner_pos hp hv hρ htρ hent hq hmin
  have hcb : c = b := by
    have h := rho_optimum_corner_sq hρ htρ hent hq hmin
    change c^2 = b * (A (1,0) (1,0)).re at h
    rw [← hmid] at h
    change c^2 = b*b at h
    exact (mul_self_inj_of_nonneg hc.le hb.le).mp (by simpa only [pow_two] using h)
  have htrace : a + 2*b + d = 1 := by
    have h : A.trace = 1 := hq.1.2
    unfold Matrix.trace Matrix.diag at h
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← hmid] at h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re] at hr
    change (a+b)+(b+d)=1 at hr
    linarith
  have hdet : 0 < a*d-b^2 := by
    have he : Function.Injective (fun i : Qubit => (i,i) : Qubit → Basis) :=
      fun _ _ he => (Prod.mk.inj he).1
    have H := (hA.submatrix he).det_pos
    rw [Matrix.det_fin_two] at H
    change 0 < A (0,0) (0,0)*A (1,1) (1,1) - A (0,0) (1,1)*A (1,1) (0,0) at H
    rw [hsym,hreal (0,0) (0,0),hreal (1,1) (1,1),hreal (0,0) (1,1)] at H
    have hd' := (Complex.lt_def.mp H).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] at hd'
    change 0 < a*d-c*c at hd'
    simpa only [hcb,pow_two] using hd'
  let t := a+d
  let x := 2*b/t
  let s := (a-d)/t
  have ht : 0 < t := add_pos ha hd
  have hx : 0 < x := div_pos (by positivity) ht
  have hrad : x^2 + s^2 < 1 := by
    dsimp [x,s]
    rw [div_pow,div_pow,← add_div,div_lt_iff₀ (pow_pos ht 2),one_mul]
    dsimp [t]
    nlinarith
  have ha' : (1+s)/(2*(1+x)) = a := by
    dsimp [s,x]
    field_simp [ht.ne', (show t+2*b ≠ 0 by positivity)]
    dsimp [t] at *
    nlinarith [congrArg (fun rr : ℝ => a*rr) htrace]
  have hb' : x/(2*(1+x)) = b := by
    dsimp [x]
    field_simp [ht.ne', (show t+2*b ≠ 0 by positivity)]
    dsimp [t] at *
    nlinarith [congrArg (fun rr : ℝ => b*rr) htrace]
  have hd' : (1-s)/(2*(1+x)) = d := by
    dsimp [s,x]
    field_simp [ht.ne', (show t+2*b ≠ 0 by positivity)]
    dsimp [t] at *
    nlinarith [congrArg (fun rr : ℝ => d*rr) htrace]
  refine ⟨x,s,hx,hrad,?_⟩
  change A = rho x 0 x s
  have hs : cornerShape A := fun _ _ hne hc => rho_optimum_only_corner_off_diagonal hρ hq hmin hne hc
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  have hfin (i : Qubit) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hfin i₁ with rfl|rfl <;> rcases hfin i₂ with rfl|rfl <;>
    rcases hfin j₁ with rfl|rfl <;> rcases hfin j₂ with rfl|rfl
  all_goals
    try (rw [hs _ _ (by decide) (by decide)]; norm_num [rho])
  all_goals
    simp [rho]
    try rw [← hmid]
    try rw [hsym]
    rw [hreal]
    first
    | exact_mod_cast ha'.symm
    | exact_mod_cast hb'.symm
    | exact_mod_cast hd'.symm
    | exact_mod_cast (hcb.trans hb'.symm)

theorem manuscriptRepeatedChart_PPT {x s : ℝ} (hx : 0 < x) (hr : x^2+s^2 < 1) :
    isPPT (rho x 0 x s) := by
  let A := rho x 0 x s
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp (rho_positiveDefinite x 0 x s
    (by linarith) (by nlinarith) (by nlinarith) (by simpa) (by simpa))
  have hshape : cornerShape A := by
    intro i j hij hc
    exact (ite_eq_right hij).trans (ite_eq_right hc)
  have hD : (evenDiagonal A).PosDef :=
    Matrix.posDef_diagonal_iff.mpr (fun i => hA.diag_pos (i := (i,i)))
  let b : ℝ := x/(2*(1+x))
  have hb : 0 ≤ b := (div_pos hx (by linarith)).le
  have hO : (transposedOddBlock A).PosSemidef := by
    have he : transposedOddBlock A = b • (Matrix.vecMulVec (fun _ : Qubit => (1 : ℂ))
        (star (fun _ : Qubit => (1 : ℂ)))) := by
      ext i j
      have hf (i : Qubit) : i=0 ∨ i=1 := by fin_cases i <;> decide
      rcases hf i with rfl|rfl <;> rcases hf j with rfl|rfl <;>
        simp [transposedOddBlock,A,rho,b,Matrix.smul_apply,Matrix.vecMulVec,Complex.real_smul]
    rw [he]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul hb
  have : Invertible (evenDiagonal A) := hD.isUnit.nonempty_invertible.some
  have hR : (Matrix.fromBlocks (evenDiagonal A) (0 : Matrix Qubit Qubit ℂ) 0
      (transposedOddBlock A)).PosSemidef := by
    have hsc := Matrix.PosDef.fromBlocks₁₁ (0 : Matrix Qubit Qubit ℂ) (transposedOddBlock A) hD
    simpa using hsc.mpr (by simpa using hO)
  have hPT' : ((partialTranspose A).submatrix evenOddBasis.symm evenOddBasis.symm).PosSemidef := by
    rw [partialTranspose_reindexed_cornerShape hshape]
    exact hR
  have hPT : (partialTranspose A).PosSemidef := by
    have he := hPT'.submatrix evenOddBasis
    rw [Matrix.submatrix_submatrix] at he
    have hid : ((⇑evenOddBasis.symm) ∘ evenOddBasis) = id :=
      funext (fun i => evenOddBasis.symm_apply_apply i)
    rwa [hid, Matrix.submatrix_id_id] at he
  exact ⟨⟨positiveSemidefinite_iff_matrix.mpr hA.posSemidef,
    rho_trace x 0 x s (by linarith)⟩,positiveSemidefinite_iff_matrix.mpr hPT⟩

def repeatedOptimizerParameterDomain : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1^2+z.2^2 < 1}

theorem repeatedOptimizerParameterDomain_open : IsOpen repeatedOptimizerParameterDomain := by
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)

/-- The true optimizer of the PPT problem is an interior point of this
two-dimensional parameter chart, despite lying on the PPT boundary. -/
theorem repeated_optimum_isLocalMax_traceLog {u : ℝ} (hu : RepeatedParameter u)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (repeatedSpectrumFamily u)) pptPauliDomain q) :
    ∃ x s : ℝ, (x,s) ∈ repeatedOptimizerParameterDomain ∧
      affineState pauliBasis q = rho x 0 x s ∧
      IsLocalMax (fun z : ℝ × ℝ => traceLog (repeatedSpectrumFamily u) (rho z.1 0 z.1 z.2))
        (x,s) := by
  obtain ⟨x,s,hx,hr,hqA⟩ := repeated_optimum_manuscript_chart hu hq hmin
  refine ⟨x,s,⟨hx,hr⟩,hqA,?_⟩
  have hρ := positiveDefinite_positiveSemidefinite (repeatedSpectrumFamily_positiveDefinite hu)
  have hρ' := positiveSemidefinite_iff_matrix.mp hρ
  have hA : positiveDefinite (affineState pauliBasis q) := by
    rw [hqA]
    exact rho_positiveDefinite x 0 x s (by linarith) (by nlinarith) (by nlinarith)
      (by simpa) (by simpa)
  show ∀ᶠ z in nhds (x,s), _ ≤ _
  filter_upwards [repeatedOptimizerParameterDomain_open.mem_nhds
    (show (x,s) ∈ repeatedOptimizerParameterDomain from ⟨hx,hr⟩)] with z hz
  have hz' : 0 < z.1 ∧ z.1^2+z.2^2 < 1 := hz
  let B := rho z.1 0 z.1 z.2
  let w := pauliCoordinates B
  have hB : isPPT B := manuscriptRepeatedChart_PPT hz'.1 hz'.2
  have hwA : affineState pauliBasis w = B := affinePauli_reconstruct hB.1.1.1 hB.1.2
  have hw : w ∈ pptPauliDomain := by
    change isPPT (affineState pauliBasis w)
    rwa [hwA]
  have hAp : positiveDefinite (affineState pauliBasis w) := by
    rw [hwA]
    exact rho_positiveDefinite z.1 0 z.1 z.2 (by linarith [hz'.1])
      (by nlinarith [hz'.2]) (by nlinarith [hz'.2]) (by simpa using hz'.1) (by simpa using hz'.1)
  have h : extendedEntropyObjective (repeatedSpectrumFamily u) q ≤
    extendedEntropyObjective (repeatedSpectrumFamily u) w := hmin hw
  rw [extendedEntropyObjective_strict hρ' hA, extendedEntropyObjective_strict hρ' hAp] at h
  have he := EReal.coe_le_coe_iff.mp h
  change -traceLog (repeatedSpectrumFamily u) (affineState pauliBasis q) ≤
    -traceLog (repeatedSpectrumFamily u) (affineState pauliBasis w) at he
  rw [hqA,hwA] at he
  exact neg_le_neg_iff.mp he

end Vienna08
