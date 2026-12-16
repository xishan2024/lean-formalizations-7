module
public import Vienna08.SimpleActualCurvePoint
public import Vienna08.SimpleOptimizerContinuity
public import Vienna08.AffineEnvelope

@[expose] public section

open Set Filter
open scoped Topology ComplexOrder

namespace Vienna08

set_option maxHeartbeats 1500000

noncomputable def simpleOptimalTraceLog (u : ℝ) : ℝ :=
  traceLog (simpleSpectrumFamily u) (affineState pauliBasis (simpleOptimizer u))

theorem simpleOptimalTraceLog_envelope {u : ℝ} (hu : SimpleParameter u) :
    HasDerivAt simpleOptimalTraceLog (-entropyObjective simpleInputSlope (simpleOptimizer u)) u := by
  let D := pptPauliDomain ∩ positivePauliDomain
  let a := fun w => -entropyObjective (simpleSpectrumFamily 0) w
  let b := fun w => -entropyObjective simpleInputSlope w
  have hAffine (t : ℝ) (q : Coord) :
      traceLog (simpleSpectrumFamily t) (affineState pauliBasis q) = a q+t*b q := by
    have h := simpleEntropy_affine_at t 0 q
    calc
      traceLog _ _ = -entropyObjective (simpleSpectrumFamily t) q := (neg_neg _).symm
      _ = _ := by rw [h,sub_zero]; dsimp [a,b]; ring
  have hopen : IsOpen {t | SimpleParameter t} := isOpen_Ioo
  have hnear : ∀ᶠ t in 𝓝 u, SimpleParameter t := hopen.mem_nhds hu
  have hM (t : ℝ) (ht : SimpleParameter t) :
      simpleOptimizer t ∈ D ∧ IsMaxOn (fun w => a w+t*b w) D (simpleOptimizer t) := by
    obtain ⟨hmem,hmin⟩ := simpleOptimizer_spec ht
    have hpos := simpleOptimizer_positive ht
    refine ⟨⟨hmem,hpos⟩,fun w hw => ?_⟩
    have hs := (positiveDefinite_iff_matrix.mp (simpleSpectrumFamily_positiveDefinite ht)).posSemidef
    have he : extendedEntropyObjective (simpleSpectrumFamily t) (simpleOptimizer t) ≤
        extendedEntropyObjective (simpleSpectrumFamily t) w := hmin hw.1
    rw [extendedEntropyObjective_strict hs hpos,extendedEntropyObjective_strict hs hw.2] at he
    have hreal := EReal.coe_le_coe_iff.mp he
    have hh : traceLog (simpleSpectrumFamily t) (affineState pauliBasis w) ≤
        traceLog (simpleSpectrumFamily t) (affineState pauliBasis (simpleOptimizer t)) := by
      exact neg_le_neg_iff.mp hreal
    rwa [hAffine,hAffine] at hh
  have hc : ContinuousAt b (simpleOptimizer u) := by
    have hb := entropyObjective_continuousOn_of_positive simpleInputSlope
      (D := positivePauliDomain) (fun _ h => h)
    apply (hb.neg _ (simpleOptimizer_positive hu)).continuousAt
    exact positivePauliDomain_open.mem_nhds (simpleOptimizer_positive hu)
  have hE := affineEnvelope_hasDerivAt a b simpleOptimizer u (hM u hu)
    (hnear.mono hM) (hc.comp (simpleOptimizer_continuousAt hu))
  apply hE.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => hAffine t (simpleOptimizer t)

theorem simpleOptimalTraceLog_chart_slope {u x η s : ℝ} (hu : SimpleParameter u)
    (hz : (x,η,s) ∈ simpleHyperbolicDomain)
    (heq : affineState pauliBasis (simpleOptimizer u) = simpleHyperbolicChart (x,η,s)) :
    HasDerivAt simpleOptimalTraceLog (s*repeatedLogH (repeatedRadius x s)/(1+1/4)) u := by
  have h := simpleOptimalTraceLog_envelope hu
  have hh (t : ℝ) : traceLog (simpleSpectrumFamily t) (affineState pauliBasis (simpleOptimizer u)) =
      -Real.log 2+simpleScalarL (1/4) (1/8) (1/2) t x η s (repeatedRadius x s)/(1+1/4) := by
    rw [heq]
    exact simple_traceLog_explicit (by norm_num) hz.1 (repeatedRadius_pos hz.1)
      (repeatedRadius_lt_one hz.1 hz.2) (repeatedRadius_sq x s).symm
  have ha := simpleEntropy_affine_at 1 0 (simpleOptimizer u)
  change -traceLog (simpleSpectrumFamily 1) (affineState pauliBasis (simpleOptimizer u)) =
    -traceLog (simpleSpectrumFamily 0) (affineState pauliBasis (simpleOptimizer u))+
      (1-0)*entropyObjective simpleInputSlope (simpleOptimizer u) at ha
  rw [hh,hh] at ha
  unfold simpleScalarL at ha
  have he : -entropyObjective simpleInputSlope (simpleOptimizer u) =
      s*repeatedLogH (repeatedRadius x s)/(1+1/4) := by linear_combination ha
  rwa [he] at h

end Vienna08
