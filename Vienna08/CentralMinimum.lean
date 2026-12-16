module

public import Vienna08.DomainClosure
public import Vienna08.LogDetBarrier

@[expose] public section

open Set
open scoped BigOperators ComplexOrder

namespace Vienna08

noncomputable def determinantProduct (q : Coord) : ℝ :=
  (affineState pauliBasis q).det.re *
    (partialTranspose (affineState pauliBasis q)).det.re

theorem continuous_determinantProduct : Continuous determinantProduct := by
  unfold determinantProduct
  apply Continuous.mul
  all_goals
    apply Complex.continuous_re.comp
    simp_rw [Matrix.det_apply']
    exact continuous_finsetSum _ fun p _ =>
      continuous_const.mul (continuous_finsetProd _ fun i _ =>
        continuous_affineState_entry pauliBasis _ _)

theorem posDef_det_re_pos {A : Operator} (hA : A.PosDef) : 0 < A.det.re := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  let ev := hA.isHermitian.eigenvalues
  change 0 < (∏ i : Basis, (ev i : ℂ)).re
  rw [← Complex.ofReal_prod Finset.univ ev, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ => hA.eigenvalues_pos i

theorem posSemidef_posDef_of_re_det_pos {A : Operator}
    (hA : A.PosSemidef) (h : 0 < A.det.re) : A.PosDef := by
  apply hA.posDef_iff_det_ne_zero.mpr
  intro hz
  rw [hz, Complex.zero_re] at h
  exact lt_irrefl _ h

theorem determinantProduct_pos {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    0 < determinantProduct q :=
  mul_pos (posDef_det_re_pos (positiveDefinite_iff_matrix.mp hq.1))
    (posDef_det_re_pos (positiveDefinite_iff_matrix.mp hq.2))

theorem strictDomain_of_determinantProduct_pos {q : Coord} (hq : q ∈ pptPauliDomain)
    (hd : 0 < determinantProduct q) : q ∈ strictDomain pauliBasis := by
  change isPPT (affineState pauliBasis q) at hq
  have hA := positiveSemidefinite_iff_matrix.mp hq.1.1
  have hB := positiveSemidefinite_iff_matrix.mp hq.2
  have ha : 0 ≤ (affineState pauliBasis q).det.re := hA.det_nonneg.1
  have hb : 0 ≤ (partialTranspose (affineState pauliBasis q)).det.re := hB.det_nonneg.1
  exact ⟨positiveDefinite_iff_matrix.mpr
      (posSemidef_posDef_of_re_det_pos hA (pos_of_mul_pos_left hd hb)),
    positiveDefinite_iff_matrix.mpr
      (posSemidef_posDef_of_re_det_pos hB (pos_of_mul_pos_right hd ha))⟩

noncomputable def barrierObjective (f : Coord → ℝ) (ε : ℝ) (q : Coord) : ℝ :=
  f q - ε * Real.log (determinantProduct q)

theorem barrierObjective_eq {q : Coord} (hq : q ∈ strictDomain pauliBasis)
    (f : Coord → ℝ) (ε : ℝ) :
    barrierObjective f ε q = f q - ε * (logDet (affineState pauliBasis q) +
      logDet (partialTranspose (affineState pauliBasis q))) := by
  unfold barrierObjective determinantProduct logDet
  rw [Real.log_mul
    (posDef_det_re_pos (positiveDefinite_iff_matrix.mp hq.1)).ne'
    (posDef_det_re_pos (positiveDefinite_iff_matrix.mp hq.2)).ne']

theorem exists_min_barrierObjective {f : Coord → ℝ}
    (hf : ContinuousOn f (strictDomain pauliBasis)) {ε : ℝ} (hε : 0 < ε)
    {L : ℝ} (hL : ∀ q ∈ strictDomain pauliBasis, L ≤ f q) :
    ∃ q ∈ strictDomain pauliBasis, IsMinOn (barrierObjective f ε) (strictDomain pauliBasis) q := by
  let F := barrierObjective f ε
  let δ := Real.exp ((L - F 0) / ε)
  have hδ : 0 < δ := Real.exp_pos _
  have hsuper {q : Coord} (hq : q ∈ strictDomain pauliBasis) (h : F q ≤ F 0) :
      δ ≤ determinantProduct q := by
    apply (Real.log_le_log_iff hδ (determinantProduct_pos hq)).mp
    change Real.log (Real.exp _) ≤ _
    rw [Real.log_exp, div_le_iff₀ hε]
    have hl := hL q hq
    change f q - ε * Real.log (determinantProduct q) ≤ F 0 at h
    linarith
  let K := pptPauliDomain ∩ {q | δ ≤ determinantProduct q}
  have hK : IsCompact K :=
    pptPauliDomain_compact.inter_right (isClosed_le continuous_const continuous_determinantProduct)
  have hsub : K ⊆ strictDomain pauliBasis := fun q hq =>
    strictDomain_of_determinantProduct_pos hq.1 (hδ.trans_le hq.2)
  have hclosure : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  have h0 : (0 : Coord) ∈ K := ⟨hclosure (strictDomain_zero pauliBasis), hsuper (strictDomain_zero pauliBasis) le_rfl⟩
  have hF : ContinuousOn F K := by
    apply (hf.mono hsub).sub
    apply continuousOn_const.mul
    exact continuous_determinantProduct.continuousOn.log (fun q hq => (hδ.trans_le hq.2).ne')
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨0, h0⟩ hF
  refine ⟨x, hsub hx, fun q hq => ?_⟩
  by_cases hqF : F q ≤ F 0
  · exact hmin (show q ∈ K from ⟨hclosure hq, hsuper hq hqF⟩)
  · exact (hmin h0).trans (le_of_lt (lt_of_not_ge hqF))

end Vienna08
