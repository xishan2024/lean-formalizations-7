module
public import Vienna08.RepeatedOptimizerContinuity
@[expose] public section
open Set Filter Matrix
open scoped Topology ComplexOrder
namespace Vienna08
set_option maxHeartbeats 850000

noncomputable def repeatedChartCoordinates (A : Operator) : ℝ × ℝ :=
  let a := (A (0,0) (0,0)).re
  let d := (A (1,1) (1,1)).re
  (2*(A (0,1) (0,1)).re/(a+d), (a-d)/(a+d))

theorem repeatedChartCoordinates_rho {x s : ℝ} (hx : 0 < x) :
    repeatedChartCoordinates (rho x 0 x s) = (x,s) := by
  have hn : 1+x ≠ 0 := by linarith
  let A := rho x 0 x s
  have ha : (A (0,0) (0,0)).re = (1+s)/(2*(1+x)) := by
    change (((1+(s:ℂ))/(2*(1+(x:ℂ)))) : ℂ).re = _
    simp only [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have hd : (A (1,1) (1,1)).re = (1-s)/(2*(1+x)) := by
    change (((1-(s:ℂ))/(2*(1+(x:ℂ)))) : ℂ).re = _
    simp only [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have hb : (A (0,1) (0,1)).re = x/(2*(1+x)) := by
    change (((x:ℂ)+0)/(2*(1+(x:ℂ)))).re = _
    simp only [add_zero, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have hh : (A (0,0) (0,0)).re+(A (1,1) (1,1)).re = 1/(1+x) := by
    rw [ha,hd]
    field_simp [hn]
    ring
  change (2*(A (0,1) (0,1)).re/((A (0,0) (0,0)).re+(A (1,1) (1,1)).re),
    ((A (0,0) (0,0)).re-(A (1,1) (1,1)).re)/((A (0,0) (0,0)).re+(A (1,1) (1,1)).re)) = (x,s)
  rw [hh,hb,ha,hd]
  apply Prod.ext <;> dsimp only <;> field_simp [hn] <;> try ring

noncomputable def repeatedOptimumZ (u : ℝ) : ℝ × ℝ :=
  repeatedChartCoordinates (affineState pauliBasis (repeatedOptimizer u))

theorem repeatedOptimumZ_spec {u : ℝ} (hu : RepeatedParameter u) :
    repeatedOptimumZ u ∈ repeatedOptimizerParameterDomain ∧
    affineState pauliBasis (repeatedOptimizer u) =
      rho (repeatedOptimumZ u).1 0 (repeatedOptimumZ u).1 (repeatedOptimumZ u).2 := by
  obtain ⟨hmem,hmin⟩ := repeatedOptimizer_spec hu
  obtain ⟨x,s,hx,hs,hq⟩ := repeated_optimum_manuscript_chart hu hmem hmin
  have he : repeatedOptimumZ u = (x,s) := by
    unfold repeatedOptimumZ
    rw [hq,repeatedChartCoordinates_rho hx]
  rw [he]
  exact ⟨⟨hx,hs⟩,hq⟩

theorem repeatedOptimumZ_continuousAt {u : ℝ} (hu : RepeatedParameter u) :
    ContinuousAt repeatedOptimumZ u := by
  let A := fun t => affineState pauliBasis (repeatedOptimizer t)
  have hA (i j : Basis) : ContinuousAt (fun t => (A t i j).re) u :=
    ContinuousAt.comp (f := repeatedOptimizer) (x := u)
      (Complex.continuous_re.continuousAt.comp
        (continuous_affineState_entry pauliBasis i j).continuousAt)
      (repeatedOptimizer_continuousAt hu)
  have hp := positiveDefinite_iff_matrix.mp (repeatedOptimizer_positive hu)
  have ha : 0 < (A u (0,0) (0,0)).re := (Complex.lt_def.mp (hp.diag_pos (i := (0,0)))).1
  have hd : 0 < (A u (1,1) (1,1)).re := (Complex.lt_def.mp (hp.diag_pos (i := (1,1)))).1
  have hden := (hA (0,0) (0,0)).add (hA (1,1) (1,1))
  have hn := (add_pos ha hd).ne'
  change ContinuousAt (fun t => (2*(A t (0,1) (0,1)).re/((A t (0,0) (0,0)).re+(A t (1,1) (1,1)).re),
    ((A t (0,0) (0,0)).re-(A t (1,1) (1,1)).re)/((A t (0,0) (0,0)).re+(A t (1,1) (1,1)).re))) u
  exact (((continuousAt_const.mul (hA (0,1) (0,1))).div hden hn)).prodMk
    (((hA (0,0) (0,0)).sub (hA (1,1) (1,1))).div hden hn)

theorem repeatedOptimumZ_globalMax {u : ℝ} (hu : RepeatedParameter u) :
    repeatedOptimumZ u ∈ repeatedOptimizerParameterDomain ∧
    IsMaxOn (fun w : ℝ × ℝ => traceLog (repeatedSpectrumFamily u) (rho w.1 0 w.1 w.2))
      repeatedOptimizerParameterDomain (repeatedOptimumZ u) := by
  obtain ⟨hD,heq⟩ := repeatedOptimumZ_spec hu
  refine ⟨hD,fun w hw => ?_⟩
  let B := rho w.1 0 w.1 w.2
  let z := pauliCoordinates B
  have hw' : 0 < w.1 ∧ w.1^2+w.2^2 < 1 := hw
  have hB := manuscriptRepeatedChart_PPT hw'.1 hw'.2
  have hzA : affineState pauliBasis z = B := affinePauli_reconstruct hB.1.1.1 hB.1.2
  have hz : z ∈ pptPauliDomain := by
    change isPPT (affineState pauliBasis z)
    rwa [hzA]
  have hzp : positiveDefinite (affineState pauliBasis z) := by
    rw [hzA]
    exact rho_positiveDefinite w.1 0 w.1 w.2 (by linarith [hw'.1])
      (by nlinarith [hw'.2]) (by nlinarith [hw'.2])
      (by simpa using hw'.1) (by simpa using hw'.1)
  have hmin := (repeatedOptimizer_spec hu).2
  have hp := repeatedOptimizer_positive hu
  have hρ := positiveSemidefinite_iff_matrix.mp ((repeatedSpectrumFamily_density hu).1)
  have h : extendedEntropyObjective (repeatedSpectrumFamily u) (repeatedOptimizer u) ≤
      extendedEntropyObjective (repeatedSpectrumFamily u) z := hmin hz
  rw [extendedEntropyObjective_strict hρ hp,extendedEntropyObjective_strict hρ hzp] at h
  have hh := EReal.coe_le_coe_iff.mp h
  change -traceLog (repeatedSpectrumFamily u) (affineState pauliBasis (repeatedOptimizer u)) ≤
      -traceLog (repeatedSpectrumFamily u) (affineState pauliBasis z) at hh
  rw [heq,hzA] at hh
  exact neg_le_neg_iff.mp hh

noncomputable def repeatedOptimalTraceLog (u : ℝ) : ℝ :=
  traceLog (repeatedSpectrumFamily u) (affineState pauliBasis (repeatedOptimizer u))

theorem repeatedOptimalTraceLog_hasDerivAt {u : ℝ} (hu : RepeatedParameter u) :
    HasDerivAt repeatedOptimalTraceLog (repeatedChartSlope (repeatedOptimumZ u).1
      (repeatedOptimumZ u).2) u := by
  have hopen : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  have hneigh : ∀ᶠ t in 𝓝 u, t ∈ {t | RepeatedParameter t} := hopen.mem_nhds hu
  apply (repeatedChartEnvelope_hasDerivAt (repeatedOptimumZ_continuousAt hu)
    (repeatedOptimumZ_globalMax hu) (hneigh.mono fun _ ht => repeatedOptimumZ_globalMax ht)).congr_of_eventuallyEq
  exact hneigh.mono fun _ ht => congrArg (traceLog (repeatedSpectrumFamily _)) (repeatedOptimumZ_spec ht).2


/-- Equation (6) with the pointwise optimizer uniquely selected for the
actual quantum problem, not assumed differentiable. -/
theorem repeatedOptimalTraceLog_rational_deriv {u : ℝ} (hu : RepeatedParameter u) :
    let x := (repeatedOptimumZ u).1
    let s := (repeatedOptimumZ u).2
    HasDerivAt repeatedOptimalTraceLog
      (repeatedRationalB (1/4) (1/2) u x s / (1+1/4)) u := by
  obtain ⟨hP,hm⟩ := repeatedOptimizer_spec hu
  obtain ⟨x,s,hxs,hq,hstat⟩ := repeated_optimum_is_stationary hu hP hm
  have hz : repeatedOptimumZ u = (x,s) := by
    unfold repeatedOptimumZ
    rw [hq,repeatedChartCoordinates_rho hxs.1]
  have hsq : (repeatedRadius x s)^2=x^2+s^2 := (repeatedRadius_sq x s).trans (add_comm _ _)
  rw [← hsq] at hstat
  have hr := repeatedRadius_pos (s := s) hxs.1
  have hr1 := repeatedRadius_lt_one hxs.1 hxs.2
  have hb := (repeatedStationary_RationalBZ (by norm_num : (1/4 : ℝ) ≠ 1/2) hu.1 hxs.1
    hr hr1 hsq hstat).2.2.1
  have hD := repeatedOptimalTraceLog_hasDerivAt hu
  rw [hz] at hD
  dsimp only
  rw [hz,hb]
  exact hD


theorem repeatedOptimum_radius_not_constant {S : Set ℝ} (hrS : ∀ u ∈ S, RepeatedParameter u)
    (hc : IsPreconnected S) (hn : S.Nontrivial) :
    ¬ ∃ r : ℝ, ∀ u ∈ S, repeatedRadius (repeatedOptimumZ u).1 (repeatedOptimumZ u).2 = r := by
  rintro ⟨r,he⟩
  obtain ⟨u,hu⟩ := hn.nonempty
  obtain ⟨hdom,_⟩ := repeatedOptimumZ_spec (hrS u hu)
  have hr : 0 < r := (he u hu) ▸ repeatedRadius_pos (s := (repeatedOptimumZ u).2) hdom.1
  have hr1 : r < 1 := (he u hu) ▸ repeatedRadius_lt_one hdom.1 hdom.2
  have hz : ContinuousOn repeatedOptimumZ S := fun t ht =>
    (repeatedOptimumZ_continuousAt (hrS t ht)).continuousWithinAt
  refine repeatedStationary_radius_not_constant hc hn (p := 1/4) (v := 1/2)
    (R := r^2) (H := repeatedLogH r) (by norm_num) (pow_ne_zero _ hr.ne')
    (repeatedLogH_pos hr hr1).ne'
    (continuous_fst.continuousOn.comp hz (mapsTo_univ _ _))
    (continuous_snd.continuousOn.comp hz (mapsTo_univ _ _))
    (fun t ht => (hrS t ht).1)
    (fun t ht => (repeatedOptimumZ_spec (hrS t ht)).1.1) ?_ ?_
  · intro t ht
    rw [← he t ht,repeatedRadius_sq,add_comm]
    rfl
  · intro t ht
    have h := hrS t ht
    obtain ⟨m,hm⟩ := repeatedOptimizer_spec h
    obtain ⟨x,s,hxs,hq,hstat⟩ := repeated_optimum_is_stationary h m hm
    have hZ : repeatedOptimumZ t = (x,s) := by
      unfold repeatedOptimumZ
      rw [hq,repeatedChartCoordinates_rho hxs.1]
    have hr' := he t ht
    simp only [Function.comp_apply]
    rw [hZ] at hr' ⊢
    rw [← hr',repeatedRadius_sq, add_comm (s^2)]
    exact hstat

end Vienna08
