module

public import Vienna08.TiltedFullRankTail
public import Vienna08.SeparableRecovery

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology BigOperators ComplexOrder

namespace Vienna08
set_option maxHeartbeats 900000
set_option maxRecDepth 2500

theorem integral_norm_tiltedCoordinateSlice {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 < t) (i : Fin 15) :
    (∫ y in initialTiltBall, ‖deriv (inverseTiltedPath hρ y) t i‖) =
      ∫ q in strictDomain pauliBasis, ‖tiltedCoordinateSlice ρ t i q‖ := by
  let g : Coord → ℝ := initialTiltBall.indicator (fun y => deriv (inverseTiltedPath hρ y) t i)
  have hg : (fun y => ‖g y‖) =
      initialTiltBall.indicator (fun y => ‖deriv (inverseTiltedPath hρ y) t i‖) := by
    funext y
    dsimp only [g]
    by_cases hy : y ∈ initialTiltBall
    · rw [indicator_of_mem hy,indicator_of_mem hy]
    · rw [indicator_of_notMem hy,indicator_of_notMem hy,norm_zero]
  have hm := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure Coord)) (f := tiltedGradient ρ t) (f' := tiltedHessianCLM ρ t)
    strictPauliDomain_open.measurableSet
    (fun q hq => (hasStrictFDerivAt_tiltedGradient ρ t hq).hasFDerivAt.hasFDerivWithinAt)
    (tiltedGradient_injOn hρ ht.le) (fun y => ‖g y‖)
  rw [tiltedGradient_image_eq_univ hρ ht.le, Measure.restrict_univ] at hm
  conv_lhs at hm => rw [hg,integral_indicator initialTiltBall_measurable]
  rw [hm]
  apply setIntegral_congr_fun strictPauliDomain_open.measurableSet
  intro q hq
  dsimp only
  rw [← tiltedCoordinateSlice_jacobian hρ ht i hq]
  change |(tiltedHessianCLM ρ t q).det| • ‖g (tiltedGradient ρ t q)‖ =
    ‖|(tiltedHessianCLM ρ t q).det| • g (tiltedGradient ρ t q)‖
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_abs]

theorem aestronglyMeasurable_tiltedCoordinateSlice (ρ : Operator) (i : Fin 15) :
    AEStronglyMeasurable (fun p : ℝ × Coord => tiltedCoordinateSlice ρ p.1 i p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (strictDomain pauliBasis))) := by
  classical
  let S : Set (ℝ × Coord) := (Set.univ : Set ℝ) ×ˢ strictDomain pauliBasis
  let G : ℝ × Coord → Coord := fun z => tiltedGradient ρ z.1 z.2
  let N : ℝ × Coord → ℝ := fun z => tiltedAdjugateMotion ρ z.1 z.2 i
  let K := Ioi (0 : ℝ) ×ˢ strictDomain pauliBasis
  let M := (volume : Measure (ℝ × Coord)).restrict K
  have hS : MeasurableSet S := MeasurableSet.univ.prod strictPauliDomain_open.measurableSet
  have hK : MeasurableSet K := measurableSet_Ioi.prod strictPauliDomain_open.measurableSet
  have hG : ContinuousOn G S := by
    intro z hz
    have hq : z.2 ∈ strictDomain pauliBasis := hz.2
    have h0 := (hasStrictFDerivAt_tiltedGradient ρ 0 hq).continuousAt
    have hf := continuousAt_entropyForce ρ hq
    have h0' : ContinuousAt (fun x : ℝ × Coord => tiltedGradient ρ 0 x.2) z :=
      h0.comp (f := Prod.snd) continuous_snd.continuousAt
    have hf' : ContinuousAt (fun x : ℝ × Coord => entropyForce ρ x.2) z :=
      hf.comp (f := Prod.snd) continuous_snd.continuousAt
    have H := (h0'.sub (continuous_fst.continuousAt.smul hf')).continuousWithinAt (s := S)
    exact H.congr (fun x _ => tiltedGradient_eq_barrier_sub_force ρ x.1 x.2)
      (tiltedGradient_eq_barrier_sub_force ρ z.1 z.2)
  have hN : ContinuousOn N S := by
    intro z hz
    have hq : z.2 ∈ strictDomain pauliBasis := hz.2
    have hH := continuousAt_hessianTimeState ρ z.1 hq
    have hf' : ContinuousAt (fun x : ℝ × Coord => entropyForce ρ x.2) z :=
      (continuousAt_entropyForce ρ hq).comp (f := Prod.snd) continuous_snd.continuousAt
    have hA : Continuous (fun p : TiltedHessMatrix × Coord => p.1.adjugate *ᵥ p.2) :=
      continuous_fst.matrix_adjugate.matrix_mulVec continuous_snd
    exact ((continuous_apply i).continuousAt.comp
      (hA.continuousAt.comp (hH.prodMk hf'))).continuousWithinAt
  let G₀ := S.piecewise G (fun _ => 0)
  let N₀ := S.piecewise N (fun _ => 0)
  have hG₀ : Measurable G₀ := hG.measurable_piecewise continuousOn_const hS
  have hN₀ : Measurable N₀ := hN.measurable_piecewise continuousOn_const hS
  let E := G₀ ⁻¹' initialTiltBall
  have hE : MeasurableSet E := hG₀ initialTiltBall_measurable
  have hF : AEStronglyMeasurable (E.indicator N₀) M :=
    (hN₀.indicator hE).aestronglyMeasurable
  have hEq : E.indicator N₀ =ᵐ[M] (fun z => tiltedCoordinateSlice ρ z.1 i z.2) := by
    filter_upwards [ae_restrict_mem hK] with z hz
    have hz' : z ∈ S := ⟨Set.mem_univ _, hz.2⟩
    have hGG : G₀ z = tiltedGradient ρ z.1 z.2 := piecewise_eq_of_mem S _ _ hz'
    have hNN : N₀ z = tiltedAdjugateMotion ρ z.1 z.2 i := piecewise_eq_of_mem S _ _ hz'
    by_cases he : tiltedGradient ρ z.1 z.2 ∈ initialTiltBall
    · rw [indicator_of_mem (show z ∈ E by change G₀ z ∈ initialTiltBall; rwa [hGG]),
        hNN, tiltedCoordinateSlice]
      rw [indicator_of_mem (show z.1 ∈ admissibleTime ρ z.2 from he)]
    · rw [indicator_of_notMem (show z ∉ E by change G₀ z ∉ initialTiltBall; rwa [hGG]),
        tiltedCoordinateSlice, indicator_of_notMem (show z.1 ∉ admissibleTime ρ z.2 from he)]
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hF.congr hEq

theorem integrable_tiltedCoordinateSlice_fullrank {ρ : Operator} (hρ : ρ.PosDef)
    (i : Fin 15) :
    Integrable (fun p : ℝ × Coord => tiltedCoordinateSlice ρ p.1 i p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (strictDomain pauliBasis))) := by
  have hF := aestronglyMeasurable_tiltedCoordinateSlice ρ i
  have hV := integrableOn_inverseTiltedVelocity_fullrank hρ i
  have hV' : Integrable (fun p : ℝ × Coord => deriv (inverseTiltedPath hρ.posSemidef p.2) p.1 i)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict initialTiltBall)) := by
    rw [Measure.prod_restrict]
    exact hV
  obtain ⟨hsec,hnorm⟩ := (integrable_prod_iff hV'.aestronglyMeasurable).1 hV'
  refine (integrable_prod_iff hF).2 ⟨?_,?_⟩
  · filter_upwards [hsec,ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht hp
    exact (integrableOn_tiltedCoordinateSlice_iff hρ.posSemidef hp i).2 ht
  · refine hnorm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht
    exact integral_norm_tiltedCoordinateSlice hρ.posSemidef ht i


/-- The manuscript's untruncated coordinate reconstruction for positive
definite inputs; the singular-input case is not part of this statement. -/
theorem manuscriptWeight_reconstructs_fullrank {ρ : Operator} (hρ : ρ.PosDef) :
    ∃ q ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) =
        ((volume : Measure Coord) initialTiltBall).toReal * q i := by
  obtain ⟨q,hq,hm,hT⟩ := inverseTiltedPath_tendsto_pptMinimizer hρ
  refine ⟨q,hq,hm,fun i => ?_⟩
  let V := fun p : ℝ × Coord => deriv (inverseTiltedPath hρ.posSemidef p.2) p.1 i
  let m := (volume : Measure ℝ).restrict (Ioi 0)
  let n := (volume : Measure Coord).restrict initialTiltBall
  have hV : Integrable V (m.prod n) := by
    dsimp only [m,n]
    rw [Measure.prod_restrict]
    exact integrableOn_inverseTiltedVelocity_fullrank hρ i
  have hF : ∀ᵐ y ∂n, (∫ t in Ioi (0 : ℝ), V (t,y)) =
      q i - inverseTiltedPath hρ.posSemidef y 0 i := by
    filter_upwards [hV.prod_left_ae] with y hy
    let f := fun t => inverseTiltedPath hρ.posSemidef y t i
    have ho : ContinuousWithinAt f (Ici 0) 0 := by
      apply continuousWithinAt_Ioi_iff_Ici.mp
      exact (continuous_apply i).continuousAt.tendsto.comp
        (inverseTiltedPath_tendsto_zero_right hρ.posSemidef y)
    have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt f (V (t,y)) t :=
      (ContinuousLinearMap.proj i : Coord →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (inverseTiltedPath_hasDerivAt hρ.posSemidef y ht).differentiableAt.hasDerivAt
    have hlim : Tendsto f atTop (𝓝 (q i)) :=
      (continuous_apply i).continuousAt.tendsto.comp (hT y)
    exact integral_Ioi_of_hasDerivAt_of_tendsto ho hd hy hlim
  have hn : IsFiniteMeasure n := ⟨by
    simpa [n] using initialTiltBall_compact.measure_lt_top (μ := volume)⟩
  have hp : Integrable (fun y => inverseTiltedPath hρ.posSemidef y 0 i) n :=
    (inverseTiltedPath_coord_continuous hρ.posSemidef 0 i).continuousOn.integrableOn_compact
      initialTiltBall_compact
  have hzero : (∫ y, inverseTiltedPath hρ.posSemidef y 0 i ∂n) = 0 := by
    simpa only [n, inverseTiltedPath, dite_eq_left (le_refl (0 : ℝ))] using
      initialMinimizer_coord_integral_zero hρ.posSemidef i
  calc
    _ = ∫ t, ∫ y, V (t,y) ∂n ∂m :=
      (integral_time_tiltedCoordinate_eq_weight hρ.posSemidef i
        (integrable_tiltedCoordinateSlice_fullrank hρ i)).symm
    _ = ∫ y, ∫ t, V (t,y) ∂m ∂n := integral_integral_swap hV
    _ = ∫ y, q i - inverseTiltedPath hρ.posSemidef y 0 i ∂n := integral_congr_ae hF
    _ = _ := by
      rw [integral_sub (integrable_const _) hp, hzero, sub_zero, integral_const]
      simp [n, Measure.real, smul_eq_mul]


theorem manuscriptWeight_separable_reconstruction_fullrank {ρ : Operator} (hρ : ρ.PosDef) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy ρ) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) /
        ((volume : Measure Coord) initialTiltBall).toReal = pauliCoordinates A i := by
  obtain ⟨q,hq,hm,H⟩ := manuscriptWeight_reconstructs_fullrank hρ
  obtain ⟨hs,hm'⟩ := operatorCrossEntropy_separable_min_of_chart hq hm
  refine ⟨affineState pauliBasis q,hs,hm',?_⟩
  intro i
  rw [pauliCoordinates_affinePauli, H i]
  have hn : ((volume : Measure Coord) initialTiltBall).toReal ≠ 0 :=
    (ENNReal.toReal_pos initialTiltBall_volume_pos.ne'
      (initialTiltBall_compact.measure_lt_top (μ := volume)).ne).ne'
  field_simp

end Vienna08
