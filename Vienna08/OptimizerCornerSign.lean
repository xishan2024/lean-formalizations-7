module

public import Vienna08.OptimizerBoundaryChart
public import Vienna08.TiltedGap

@[expose] public section

open Matrix Set Filter
open scoped ComplexOrder Topology

namespace Vienna08
set_option maxHeartbeats 1000000

theorem entropyObjective_support_on_positive_chart {ρ : Operator} (hρ : ρ.PosSemidef)
    {q r : Coord} (hq : q ∈ positivePauliDomain) (hr : r ∈ positivePauliDomain) :
    -(ρ * dLog (affineState pauliBasis q)
      (affineState pauliBasis r - affineState pauliBasis q)).trace.re ≤
      entropyObjective ρ r - entropyObjective ρ q := by
  let P : ℝ →ᵃ[ℝ] Coord := AffineMap.lineMap q r
  let F := entropyObjective ρ ∘ P
  have hC : ConvexOn ℝ (P ⁻¹' positivePauliDomain) F :=
    (entropyObjective_convexOn_of_psd hρ positivePauliDomain_open
      positivePauliDomain_convex (fun _ hz => hz)).comp_affineMap P
  have h0 : (0 : ℝ) ∈ P ⁻¹' positivePauliDomain := by
    simpa only [mem_preimage, P, AffineMap.lineMap_apply_zero] using hq
  have h1 : (1 : ℝ) ∈ P ⁻¹' positivePauliDomain := by
    simpa only [mem_preimage, P, AffineMap.lineMap_apply_one] using hr
  have hD : HasDerivAt F
      (-(ρ * dLog (affineState pauliBasis q)
        (affineState pauliBasis r - affineState pauliBasis q)).trace.re) 0 := by
    apply (hasDerivAt_traceLog (positiveDefinite_iff_matrix.mp hq) ρ
      (affineState pauliBasis r - affineState pauliBasis q)).neg.congr_of_eventuallyEq
    filter_upwards with s
    change -traceLog ρ (affineState pauliBasis (P s)) = -traceLog ρ
      (affineState pauliBasis q + s • (affineState pauliBasis r - affineState pauliBasis q))
    dsimp only [P]
    rw [AffineMap.lineMap_apply_module]
    exact congrArg (fun M => -traceLog ρ M) (affineState_coordinateSegment pauliBasis q r s)
  simpa [slope_def_field, F, P] using hC.le_slope_of_hasDerivAt h0 h1 zero_lt_one hD


theorem rho_corner_dLog_at_diag {p δ v u : ℝ} {A : Operator} (hA : A.PosDef)
    (ht : Aᵀ = A)
    (hre : (A (0,0) (1,1)).im = 0) :
    let d := fun i : Basis => (A i i).re
    let D := Matrix.diagonal fun i => (d i : ℂ)
    ((rho p δ v u) * dLog D (A-D)).trace.re =
      v / (2*(1+p)) * (A (0,0) (1,1)).re *
        (scalarLogDivDiff (d (0,0)) (d (1,1)) +
          scalarLogDivDiff (d (1,1)) (d (0,0))) := by
  dsimp only
  let d := fun i : Basis => (A i i).re
  have hd (i : Basis) : 0 < d i := (Complex.lt_def.mp (hA.diag_pos (i := i))).1
  rw [dLog_diagonal d hd]
  have hdiag (i : Basis) : ((A i i).re : ℂ) = A i i := by
    have h := (Complex.lt_def.mp (hA.diag_pos (i := i))).2
    apply Complex.ext
    · simp
    · simpa using h
  have hh : A (1,1) (0,0) = A (0,0) (1,1) :=
    congrArg (fun B : Operator => B (0,0) (1,1)) ht
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, spectralDividedDifference, Matrix.sub_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.add_re]
  have h00 := hdiag (0,0)
  have h01 := hdiag (0,1)
  have h10 := hdiag (1,0)
  have h11 := hdiag (1,1)
  simp only [rho, Matrix.diagonal_apply, Prod.mk.injEq, and_true,
    Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, and_false, or_false, false_or,
    ite_true, ite_false, Fin.isValue, h00,h01,h10,h11,sub_self,sub_zero,zero_mul,mul_zero,
    Complex.zero_re,add_zero,zero_add,hh]
  have eh : A (0,0) (1,1) = ((A (0,0) (1,1)).re : ℂ) := by
    apply Complex.ext <;> simp [hre]
  rw [eh]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_one, ← Complex.ofReal_ofNat,Complex.ofReal_re]
  ring

theorem rho_optimum_corner_nonneg {p δ v u : ℝ} (hp : -1 < p) (hv : 0 < v)
    (hρ : (rho p δ v u).PosDef)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (rho p δ v u)) pptPauliDomain q) :
    0 ≤ (affineState pauliBasis q (0,0) (1,1)).re := by
  let A := affineState pauliBasis q
  have h0 : (0 : Coord) ∈ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure (strictDomain_zero pauliBasis)
  have hfin : extendedEntropyObjective (rho p δ v u) q ≠ ⊤ := by
    apply LT.lt.ne (lt_of_le_of_lt (hmin h0) ?_)
    rw [extendedEntropyObjective_strict hρ.posSemidef (strictDomain_zero pauliBasis).1]
    exact EReal.coe_lt_top _
  have hqd := entropy_finite_implies_positive hρ hq hfin
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hqd
  let d := fun i : Basis => (A i i).re
  let D := Matrix.diagonal fun i => (d i : ℂ)
  have hd (i : Basis) : 0 < d i := (Complex.lt_def.mp (hA.diag_pos (i := i))).1
  have hD : D.PosDef := Matrix.posDef_diagonal_iff.mpr
    (fun i => Complex.lt_def.mpr ⟨hd i, rfl⟩)
  have heq (i : Basis) : D i i = A i i := by
    change (Matrix.diagonal fun i => (d i : ℂ)) i i = A i i
    rw [Matrix.diagonal_apply_eq]
    have h := (Complex.lt_def.mp (hA.diag_pos (i := i))).2
    apply Complex.ext
    · simp [d]
    · simpa using h
  have htrace : D.trace = 1 := by
    unfold Matrix.trace Matrix.diag
    simp_rw [heq]
    exact hq.1.2
  have hPT : partialTranspose D = D := by
    ext i j
    by_cases h : i = j
    · subst j
      rfl
    · have hij : (i.1,j.2) ≠ (j.1,i.2) := by
        intro e
        have he := Prod.mk.inj e
        exact h (Prod.ext he.1 he.2.symm)
      exact (Matrix.diagonal_apply_ne _ hij).trans (Matrix.diagonal_apply_ne _ h).symm
  let z := pauliCoordinates D
  have hz : affineState pauliBasis z = D := affinePauli_reconstruct
    (hermitian_iff_matrix.mpr hD.isHermitian) htrace
  have hzP : z ∈ positivePauliDomain := by
    change positiveDefinite (affineState pauliBasis z)
    rw [hz]
    exact positiveDefinite_iff_matrix.mpr hD
  have hzPPT : z ∈ pptPauliDomain := by
    change isPPT (affineState pauliBasis z)
    rw [hz]
    refine ⟨⟨positiveSemidefinite_iff_matrix.mpr hD.posSemidef, htrace⟩,?_⟩
    rw [hPT]
    exact positiveSemidefinite_iff_matrix.mpr hD.posSemidef
  have hle := entropyObjective_support_on_positive_chart hρ.posSemidef hzP (show q ∈ positivePauliDomain from hqd)
  rw [hz] at hle
  have hmin' : extendedEntropyObjective (rho p δ v u) q ≤ extendedEntropyObjective (rho p δ v u) z := hmin hzPPT
  rw [extendedEntropyObjective_strict hρ.posSemidef hqd,
    extendedEntropyObjective_strict hρ.posSemidef hzP] at hmin'
  have hnonpos := EReal.coe_le_coe_iff.mp hmin'
  have ht : Aᵀ = A := entropy_optimum_fixed_transpose hρ (rho_symmetric p δ v u) hq hmin
  have hre : (A (0,0) (1,1)).im = 0 := rho_optimum_entry_is_real hρ hq hmin _ _
  have hm := rho_corner_dLog_at_diag (p := p) (δ := δ) (v := v) (u := u) hA ht hre
  change -((rho p δ v u)*dLog D (A-D)).trace.re ≤ _ at hle
  rw [hm] at hle
  by_contra! hn
  change (A (0,0) (1,1)).re < 0 at hn
  have hpv : 0 < v/(2*(1+p)) := div_pos hv (by linarith)
  have hh := add_pos (scalarLogDivDiff_pos (hd (0,0)) (hd (1,1)))
      (scalarLogDivDiff_pos (hd (1,1)) (hd (0,0)))
  have hneg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpv hn) hh
  linarith

theorem rho_optimum_corner_pos {p δ v u : ℝ} (hp : -1 < p) (hv : 0 < v)
    (hρ : (rho p δ v u).PosDef)
    (htr : (rho p δ v u).trace = 1) (hent : ¬ isPPT (rho p δ v u))
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (rho p δ v u)) pptPauliDomain q) :
    0 < (affineState pauliBasis q (0,0) (1,1)).re := by
  have hA := (fullrank_nonPPT_optimum_boundary hρ htr hent hq hmin).1
  have hsq := rho_optimum_corner_sq hρ htr hent hq hmin
  have h₁ := (Complex.lt_def.mp (hA.diag_pos (i := (0,1)))).1
  have h₂ := (Complex.lt_def.mp (hA.diag_pos (i := (1,0)))).1
  have hs : 0 < (affineState pauliBasis q (0,0) (1,1)).re ^ 2 := hsq.symm ▸ mul_pos h₁ h₂
  have hn := rho_optimum_corner_nonneg hp hv hρ hq hmin
  exact lt_of_le_of_ne hn (fun h => hs.ne' (by rw [← h]; norm_num))

end Vienna08
