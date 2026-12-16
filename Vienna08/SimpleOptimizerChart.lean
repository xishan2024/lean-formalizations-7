module
public import Vienna08.RepeatedOptimizerChart
public import Vienna08.SimpleSpectrumInputEigenvalues

@[expose] public section

open Matrix Set
open scoped ComplexOrder

namespace Vienna08

set_option maxHeartbeats 1200000

/-- Exact unequal-middle PPT-boundary chart of the actual optimizer. The
coordinate w is x sinh η, so its square plus x² is R². -/
theorem simple_optimum_manuscript_chart {u : ℝ} (hu : SimpleParameter u)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (simpleSpectrumFamily u)) pptPauliDomain q) :
    ∃ R w x s : ℝ, 0 < x ∧ |w| < R ∧ x^2+s^2 < 1 ∧ R^2 = x^2+w^2 ∧
      affineState pauliBasis q = rho R w x s := by
  let A := affineState pauliBasis q
  have hρ := positiveDefinite_iff_matrix.mp (simpleSpectrumFamily_positiveDefinite hu)
  have htρ : (simpleSpectrumFamily u).trace = 1 := (simpleSpectrumFamily_density hu).2
  have hent : ¬ isPPT (simpleSpectrumFamily u) := by
    intro h
    exact rho_partialTranspose_notPSD (1/4) (1/8) (1/2) u (by norm_num) (by norm_num) h.2
  have hA : A.PosDef := (fullrank_nonPPT_optimum_boundary hρ htρ hent hq hmin).1
  have hp : (-1 : ℝ) < 1/4 := by norm_num
  have hv : (0 : ℝ) < 1/2 := by norm_num
  have hreal (i j : Basis) : A i j = ((A i j).re : ℂ) := by
    have h := rho_optimum_entry_is_real hρ hq hmin i j
    apply Complex.ext
    · simp
    · exact h.trans (Complex.ofReal_im _).symm
  have hsym : A (1,1) (0,0) = A (0,0) (1,1) :=
    congrArg (fun X : Operator => X (0,0) (1,1))
      (entropy_optimum_fixed_transpose hρ (rho_symmetric (1/4) (1/8) (1/2) u) hq hmin)
  let a := (A (0,0) (0,0)).re
  let b := (A (0,1) (0,1)).re
  let e := (A (1,0) (1,0)).re
  let d := (A (1,1) (1,1)).re
  let c := (A (0,0) (1,1)).re
  have ha : 0 < a := (Complex.lt_def.mp (hA.diag_pos (i := (0,0)))).1
  have hb : 0 < b := (Complex.lt_def.mp (hA.diag_pos (i := (0,1)))).1
  have he : 0 < e := (Complex.lt_def.mp (hA.diag_pos (i := (1,0)))).1
  have hd : 0 < d := (Complex.lt_def.mp (hA.diag_pos (i := (1,1)))).1
  have hc : 0 < c := rho_optimum_corner_pos hp hv hρ htρ hent hq hmin
  have hc2 : c^2 = b*e := rho_optimum_corner_sq hρ htρ hent hq hmin
  have htrace : a + b + e + d = 1 := by
    have h : A.trace = 1 := hq.1.2
    unfold Matrix.trace Matrix.diag at h
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re] at hr
    change (a+b)+(e+d)=1 at hr
    linarith
  have hdet : 0 < a*d-c^2 := by
    have e' : Function.Injective (fun i : Qubit => (i,i) : Qubit → Basis) :=
      fun _ _ heq => (Prod.mk.inj heq).1
    have H := (hA.submatrix e').det_pos
    rw [Matrix.det_fin_two] at H
    change 0 < A (0,0) (0,0)*A (1,1) (1,1)-A (0,0) (1,1)*A (1,1) (0,0) at H
    rw [hsym,hreal (0,0) (0,0),hreal (1,1) (1,1),hreal (0,0) (1,1)] at H
    have hd' := (Complex.lt_def.mp H).1
    simp only [Complex.zero_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] at hd'
    simpa only [pow_two] using hd'
  let t := a+d
  let R := (b+e)/t
  let w := (b-e)/t
  let x := 2*c/t
  let s := (a-d)/t
  have ht : 0 < t := add_pos ha hd
  have hx : 0 < x := div_pos (by positivity) ht
  have hw : |w| < R := by
    rw [abs_lt]
    constructor
    · rw [show -R = (-(b+e))/t by change -((b+e)/t) = _; ring]
      exact (div_lt_div_iff_of_pos_right ht).mpr (by linarith)
    · exact (div_lt_div_iff_of_pos_right ht).mpr (by linarith)
  have hrad : x^2+s^2 < 1 := by
    dsimp [x,s]
    rw [div_pow,div_pow,← add_div,div_lt_iff₀ (pow_pos ht 2),one_mul]
    dsimp [t]
    nlinarith
  have hR : R^2=x^2+w^2 := by
    dsimp [R,x,w]
    rw [div_pow,div_pow,div_pow,← add_div]
    congr 1
    nlinarith
  have hden : 2*(1+R)=2/t := by
    dsimp [R]
    field_simp [ht.ne']
    dsimp [t]
    linarith
  have ha' : (1+s)/(2*(1+R)) = a := by
    rw [hden]; dsimp [s]; field_simp [ht.ne']; dsimp [t]; ring
  have hb' : (R+w)/(2*(1+R)) = b := by
    rw [hden]; dsimp [R,w]; field_simp [ht.ne']; ring
  have he' : (R-w)/(2*(1+R)) = e := by
    rw [hden]; dsimp [R,w]; field_simp [ht.ne']; ring
  have hd' : (1-s)/(2*(1+R)) = d := by
    rw [hden]; dsimp [s]; field_simp [ht.ne']; dsimp [t]; ring
  have hc' : x/(2*(1+R)) = c := by rw [hden]; dsimp [x]; field_simp [ht.ne']
  refine ⟨R,w,x,s,hx,hw,hrad,hR,?_⟩
  change A = rho R w x s
  have hs : cornerShape A := fun _ _ hne hcn => rho_optimum_only_corner_off_diagonal hρ hq hmin hne hcn
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  rcases qubitZeroOrOne i₁ with rfl|rfl <;> rcases qubitZeroOrOne i₂ with rfl|rfl <;>
    rcases qubitZeroOrOne j₁ with rfl|rfl <;> rcases qubitZeroOrOne j₂ with rfl|rfl
  all_goals try (rw [hs _ _ (by decide) (by decide)]; norm_num [rho])
  all_goals
    simp [rho]
    try rw [hsym]
    rw [hreal]
    first
    | exact_mod_cast ha'.symm
    | exact_mod_cast hb'.symm
    | exact_mod_cast he'.symm
    | exact_mod_cast hd'.symm
    | exact_mod_cast hc'.symm

theorem manuscriptSimpleChart_PPT {R w x s : ℝ} (hx : 0 < x)
    (hw : |w| < R) (hr : x^2+s^2 < 1) (hR : R^2 = x^2+w^2) :
    isPPT (rho R w x s) := by
  have hR0 : 0 < R := (abs_nonneg w).trans_lt hw
  have hw' := abs_lt.mp hw
  have hb : 0 < R+w := by linarith
  have he : 0 < R-w := by linarith
  let A := rho R w x s
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp
    (rho_positiveDefinite R w x s (by linarith) (by nlinarith) (by nlinarith) hb he)
  have hshape : cornerShape A := by
    intro i j hij hc
    exact (ite_eq_right hij).trans (ite_eq_right hc)
  have hD : (evenDiagonal A).PosDef :=
    Matrix.posDef_diagonal_iff.mpr (fun i => hA.diag_pos (i := (i,i)))
  let a := Real.sqrt (R+w)
  have ha : 0 < a := Real.sqrt_pos.2 hb
  have ha2 : a^2 = R+w := Real.sq_sqrt hb.le
  have hxy : (x/a)^2 = R-w := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ ha.ne'),ha2]
    nlinarith
  have hxya : a*(x/a)=x := by rw [mul_comm]; exact div_mul_cancel₀ _ ha.ne'
  let vec : Qubit → ℂ := fun i => if i=0 then (a : ℂ) else ((x/a : ℝ) : ℂ)
  let b : ℝ := 1/(2*(1+R))
  have hO : (transposedOddBlock A).PosSemidef := by
    have heq : transposedOddBlock A = b • (Matrix.vecMulVec vec (star vec)) := by
      ext i j
      rcases qubitZeroOrOne i with rfl|rfl <;> rcases qubitZeroOrOne j with rfl|rfl
      · change ((R : ℂ)+(w : ℂ))/(2*(1+(R : ℂ))) =
          (b : ℂ)*((a : ℂ)*star (a : ℂ))
        rw [Complex.star_def,Complex.conj_ofReal]
        have hy : (R+w)/(2*(1+R)) = b*(a*a) := by
          rw [← pow_two,ha2]; dsimp [b]; ring
        exact_mod_cast hy
      · change (x : ℂ)/(2*(1+(R : ℂ))) =
          (b : ℂ)*((a : ℂ)*star ((x/a : ℝ) : ℂ))
        rw [Complex.star_def,Complex.conj_ofReal]
        have hy : x/(2*(1+R)) = b*(a*(x/a)) := by rw [hxya]; dsimp [b]; ring
        exact_mod_cast hy
      · change (x : ℂ)/(2*(1+(R : ℂ))) =
          (b : ℂ)*(((x/a : ℝ) : ℂ)*star (a : ℂ))
        rw [Complex.star_def,Complex.conj_ofReal]
        have hy : x/(2*(1+R)) = b*((x/a)*a) := by rw [mul_comm (x/a) a,hxya]; dsimp [b]; ring
        exact_mod_cast hy
      · change ((R : ℂ)-(w : ℂ))/(2*(1+(R : ℂ))) =
          (b : ℂ)*(((x/a : ℝ) : ℂ)*star ((x/a : ℝ) : ℂ))
        rw [Complex.star_def,Complex.conj_ofReal]
        have hy : (R-w)/(2*(1+R)) = b*((x/a)*(x/a)) := by rw [← pow_two,hxy]; dsimp [b]; ring
        exact_mod_cast hy
    rw [heq]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by dsimp [b]; positivity)
  have : Invertible (evenDiagonal A) := hD.isUnit.nonempty_invertible.some
  have hBlock : (Matrix.fromBlocks (evenDiagonal A) (0 : Matrix Qubit Qubit ℂ) 0
      (transposedOddBlock A)).PosSemidef := by
    have hsc := Matrix.PosDef.fromBlocks₁₁ (0 : Matrix Qubit Qubit ℂ) (transposedOddBlock A) hD
    simpa using hsc.mpr (by simpa using hO)
  have hPT' : ((partialTranspose A).submatrix evenOddBasis.symm evenOddBasis.symm).PosSemidef := by
    rw [partialTranspose_reindexed_cornerShape hshape]
    exact hBlock
  have hPT : (partialTranspose A).PosSemidef := by
    have h := hPT'.submatrix evenOddBasis
    rw [Matrix.submatrix_submatrix] at h
    have hid : ((⇑evenOddBasis.symm) ∘ evenOddBasis) = id :=
      funext (fun i => evenOddBasis.symm_apply_apply i)
    rwa [hid,Matrix.submatrix_id_id] at h
  exact ⟨⟨positiveSemidefinite_iff_matrix.mpr hA.posSemidef,rho_trace R w x s (by linarith)⟩,
    positiveSemidefinite_iff_matrix.mpr hPT⟩

end Vienna08
