module

public import Vienna08.EntropyUnitarySymmetry
public import Vienna08.TracePairing

@[expose] public section

open Set Matrix MeasureTheory Filter
open scoped ComplexOrder Interval Topology

namespace Vienna08
set_option maxHeartbeats 800000

noncomputable local instance : NormedAddCommGroup Operator := Matrix.normedAddCommGroup
noncomputable local instance : NormedSpace ℂ Operator := Matrix.normedSpace
noncomputable local instance : NormedSpace ℝ Operator := Matrix.normedSpace
noncomputable local instance : ENormedAddMonoid Operator :=
  inferInstanceAs (ENormedAddMonoid (Basis → Basis → ℂ))

theorem dLog_self_eq_identity {A : Operator} (hA : A.PosDef) : dLog A A = 1 := by
  obtain ⟨U,s,hs,h⟩ := exists_positive_eigenbasis hA
  have hD : spectralDividedDifference s (diagonal fun i => (s i : ℂ)) = 1 := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [spectralDividedDifference, Matrix.diagonal_apply_eq, scalarLogDivDiff,
        ite_true, Complex.ofReal_inv, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hs i).ne')
    · simp [spectralDividedDifference,Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]
  have hA' : (Unitary.conjStarAlgAut ℂ Operator U (diagonal fun i => (s i : ℂ))).PosDef :=
    h ▸ hA
  rw [h, dLog_spectral U s hs hA', hD, map_one]

theorem dLog_pairing_symm {A : Operator} (hA : A.PosDef) (V W : Operator) :
    (V * dLog A W).trace.re = (W * dLog A V).trace.re := by
  rw [dLog_integral hA, dLog_integral hA]
  change tracePairingCLM V (∫ u in (0 : ℝ)..1, dLogIntegrand A W u) =
    tracePairingCLM W (∫ u in (0 : ℝ)..1, dLogIntegrand A V u)
  calc
    _ = ∫ u in (0 : ℝ)..1, tracePairingCLM V (dLogIntegrand A W u) :=
      ((tracePairingCLM V).intervalIntegral_comp_comm (dLogIntegrand_intervalIntegrable hA W)).symm
    _ = ∫ u in (0 : ℝ)..1, tracePairingCLM W (dLogIntegrand A V u) := by
      apply intervalIntegral.integral_congr
      intro u _
      let R := (logSegment A u)⁻¹
      change (V*(R*W*R)).trace.re = (W*(R*V*R)).trace.re
      apply congrArg Complex.re
      calc
        _ = ((V*R)*(W*R)).trace := by simp only [mul_assoc]
        _ = ((W*R)*(V*R)).trace := trace_mul_comm _ _
        _ = _ := by simp only [mul_assoc]
    _ = _ := (tracePairingCLM W).intervalIntegral_comp_comm (dLogIntegrand_intervalIntegrable hA V)

theorem dLog_pairing_self_pos {A V : Operator} (hA : A.PosDef)
    (hV : V.IsHermitian) (hne : V ≠ 0) :
    0 < (V * dLog A V).trace.re := by
  rw [dLog_integral hA]
  change 0 < tracePairingCLM V (∫ u in (0 : ℝ)..1, dLogIntegrand A V u)
  have hInt : (∫ u in (0 : ℝ)..1, tracePairingCLM V (dLogIntegrand A V u)) =
      tracePairingCLM V (∫ u in (0 : ℝ)..1, dLogIntegrand A V u) :=
    (tracePairingCLM V).intervalIntegral_comp_comm (dLogIntegrand_intervalIntegrable hA V)
  apply lt_of_lt_of_eq _ hInt
  have hR := continuousOn_logSegment_inv hA
  have hC : ContinuousOn (fun u => tracePairingCLM V (dLogIntegrand A V u)) (Icc 0 1) :=
    (tracePairingCLM V).continuous.comp_continuousOn ((hR.mul continuousOn_const).mul hR)
  have hp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      0 < tracePairingCLM V (dLogIntegrand A V u) := by
    let R := (logSegment A u)⁻¹
    have hRp : R.PosDef := (logSegment_posDef hA hu).inv
    have hy : (V*R*V).PosSemidef := by
      simpa only [hV.eq,Matrix.mul_assoc] using hRp.posSemidef.conjTranspose_mul_mul_same V
    have hyn : V*R*V ≠ 0 := by
      intro hz
      apply resolventHessian_ne_zero hRp hV hne
      calc
        R*V*R*V*R = R*(V*R*V)*R := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hz,mul_zero,zero_mul]
    have hh := trace_mul_pd_pos hRp hy hyn
    change 0 < (V*(R*V*R)).trace.re
    have he : (V*(R*V*R)).trace = (R*(V*R*V)).trace := by
      calc
        _ = ((V*R*V)*R).trace := by simp only [mul_assoc]
        _ = _ := trace_mul_comm _ _
    rwa [he]
  exact intervalIntegral.integral_pos zero_lt_one hC
    (fun u hu => (hp u (Ioc_subset_Icc_self hu)).le) ⟨1, by norm_num, hp 1 (by norm_num)⟩

/-- A PPT optimizer in the strict interior must be the input itself. This
uses the actual trace-log objective and varies along the trace-one line to ρ. -/
theorem strict_ppt_entropy_optimum_eq_input {ρ : Operator}
    (hρ : ρ.PosDef) (htr : ρ.trace = 1) {q : Coord}
    (hq : q ∈ strictDomain pauliBasis)
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q) :
    affineState pauliBasis q = ρ := by
  let A := affineState pauliBasis q
  let V := ρ - A
  let w := pauliCoordinates ρ - q
  have ha : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hrec : affineState pauliBasis (pauliCoordinates ρ) = ρ :=
    affinePauli_reconstruct (hermitian_iff_matrix.mpr hρ.isHermitian) htr
  have hV : chartDirection pauliBasis w = V := by
    have h := affineState_add_direction pauliBasis q w 1
    rw [one_smul,one_smul,show q+w = pauliCoordinates ρ by dsimp [w]; abel,hrec] at h
    change ρ = A + chartDirection pauliBasis w at h
    dsimp [V]
    abel_nf at h ⊢
    rw [h]
    abel
  have hline (t : ℝ) : affineState pauliBasis (q+t • w) = A+t • V := by
    rw [affineState_add_direction, hV]
  have hsub : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  let F := fun t : ℝ => -traceLog ρ (A+t • V)
  have hlocal : IsLocalMin F 0 := by
    have hw : ContinuousAt (fun t : ℝ => q+t • w) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hw' : Tendsto (fun t : ℝ => q+t • w) (𝓝 0) (𝓝 q) := by
      simpa [zero_smul,add_zero] using hw.tendsto
    filter_upwards [hw' (strictPauliDomain_open.mem_nhds hq)] with t ht
    have ht' : q+t • w ∈ strictDomain pauliBasis := ht
    have h : extendedEntropyObjective ρ q ≤ extendedEntropyObjective ρ (q+t • w) :=
      hmin (hsub ht')
    rw [extendedEntropyObjective_strict hρ.posSemidef hq.1,
      extendedEntropyObjective_strict hρ.posSemidef ht'.1] at h
    have h' := EReal.coe_le_coe_iff.mp h
    change -traceLog ρ A ≤ -traceLog ρ (affineState pauliBasis (q+t • w)) at h'
    dsimp [F]
    rw [zero_smul,add_zero,← hline]
    exact h'
  have hz : (ρ * dLog A V).trace.re = 0 := by
    have h := hlocal.hasDerivAt_eq_zero (hasDerivAt_traceLog ha ρ V).neg
    exact neg_eq_zero.mp h
  have htA : A.trace = 1 := affinePauli_trace q
  have htV : V.trace = 0 := by dsimp [V]; rw [Matrix.trace_sub,htr,htA,sub_self]
  have hz' : (A * dLog A V).trace.re = 0 := by
    rw [dLog_pairing_symm ha A V, dLog_self_eq_identity ha, mul_one, htV, Complex.zero_re]
  have hzero : (V * dLog A V).trace.re = 0 := by
    change ((ρ-A)*dLog A V).trace.re = 0
    rw [sub_mul,Matrix.trace_sub,Complex.sub_re,hz,hz',sub_self]
  by_contra hn
  have hHerm : V.IsHermitian := hρ.isHermitian.sub ha.isHermitian
  have hne : V ≠ 0 := sub_ne_zero.mpr (fun h => hn h.symm)
  exact (dLog_pairing_self_pos ha hHerm hne).ne' hzero

theorem entangled_input_optimum_not_strictPPT {ρ : Operator}
    (hρ : ρ.PosDef) (htr : ρ.trace = 1) (hent : ¬ isPPT ρ) {q : Coord}
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q) :
    q ∉ strictDomain pauliBasis := by
  intro hq
  have hsub : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  have hp : isPPT (affineState pauliBasis q) := hsub hq
  exact hent ((strict_ppt_entropy_optimum_eq_input hρ htr hq hmin) ▸ hp)

/-- For full-rank non-PPT input, the optimum is positive definite, but its
partial transpose has zero determinant. -/
theorem fullrank_nonPPT_optimum_boundary {ρ : Operator}
    (hρ : ρ.PosDef) (htr : ρ.trace = 1) (hent : ¬ isPPT ρ)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q) :
    (affineState pauliBasis q).PosDef ∧
      (partialTranspose (affineState pauliBasis q)).det = 0 := by
  have h0 : (0 : Coord) ∈ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure (strictDomain_zero pauliBasis)
  have hfin : extendedEntropyObjective ρ q ≠ ⊤ := by
    apply LT.lt.ne (lt_of_le_of_lt (hmin h0) ?_)
    rw [extendedEntropyObjective_strict hρ.posSemidef (strictDomain_zero pauliBasis).1]
    exact EReal.coe_lt_top _
  have hA := entropy_finite_implies_positive hρ hq hfin
  refine ⟨positiveDefinite_iff_matrix.mp hA,?_⟩
  by_contra hn
  have hPT : (partialTranspose (affineState pauliBasis q)).PosSemidef :=
    positiveSemidefinite_iff_matrix.mp hq.2
  exact (entangled_input_optimum_not_strictPPT hρ htr hent hmin)
    ⟨hA,positiveDefinite_iff_matrix.mpr (hPT.posDef_iff_det_ne_zero.mpr hn)⟩

end Vienna08
