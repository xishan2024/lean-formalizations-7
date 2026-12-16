module
public import Vienna08.SimpleObjectiveGerm

@[expose] public section

open Set Filter Differential Polynomial
open scoped Topology Differential RatFunc

namespace Vienna08
set_option maxHeartbeats 1700000

theorem simpleParameter_is_repeated {u : ℝ} (hu : SimpleParameter u) :
    RepeatedParameter u := by
  have hS : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hs : 1/3 < Real.sqrt 3/2 := by nlinarith
  exact ⟨hu.1,hu.2.trans hs⟩

noncomputable def simpleInputSelfCorrection : ℝ :=
  (3/20)*Real.log (3/20)+(1/20)*Real.log (1/20)-2*(1/10)*Real.log (1/10)

theorem simpleInput_selfTraceLog_eq_repeated_add {u : ℝ} (hu : SimpleParameter u) :
    traceLog (simpleSpectrumFamily u) (simpleSpectrumFamily u) =
      traceLog (repeatedSpectrumFamily u) (repeatedSpectrumFamily u) + simpleInputSelfCorrection := by
  let r := repeatedInputRadius u
  have ⟨hr,hr1⟩ := repeatedInputRadius_range (simpleParameter_is_repeated hu)
  have hr2 : u^2+(1/2)^2=r^2 := (repeatedInputRadius_sq u).symm
  have he := unequal_traceLog_weighted (p:=1/4) (δ:=1/8) (v:=1/2) (u:=u)
    (R:=1/4) (w:=1/8) (x:=1/2) (s:=u) (r:=r) (by norm_num) hr hr1 hr2
  have he' := repeatedFamily_selfTraceLog_explicit (p:=1/4) (by norm_num) hr hr1 hr2
  have hC : u*(u/r)+(1/2)*(1/2/r)=r := by
    calc
      _ = (u^2+(1/2)^2)/r := by ring
      _ = r := by rw [hr2,pow_two,mul_div_cancel_right₀ _ hr.ne']
  have hplus : 1+u*(u/r)+(1/2)*(1/2/r)=1+r := by linarith
  have hminus : 1-u*(u/r)-(1/2)*(1/2/r)=1-r := by linarith
  unfold simpleSpectrumFamily repeatedSpectrumFamily
  rw [he,he',Fin.sum_univ_four]
  norm_num [unequalChartEigenvalues,unequalChartWeights,chartEigenvalues,simpleInputSelfCorrection]
  rw [hplus,hminus]
  dsimp [r]
  ring

noncomputable def simpleEvenSelfTraceGerm {u : ℝ} (hu : SimpleParameter u) :
    RealMeromorphicGerm u :=
  repeatedMeromorphicLambda u 0 * repeatedMeromorphicLogLambda (simpleParameter_is_repeated hu) 0 +
    repeatedMeromorphicLambda u 1 * repeatedMeromorphicLogLambda (simpleParameter_is_repeated hu) 1 +
    2*repeatedMeromorphicLambda u 2 * repeatedMeromorphicLogLambda (simpleParameter_is_repeated hu) 2

noncomputable def simpleMeromorphicEntropy {u : ℝ} (hu : SimpleParameter u) : RealMeromorphicGerm u :=
  simpleEvenSelfTraceGerm hu +
    algebraMap ℝ (RealMeromorphicGerm u) simpleInputSelfCorrection - simpleMeromorphicM hu

noncomputable def simpleRelativeEntropyValue (u : ℝ) : ℝ :=
  traceLog (simpleSpectrumFamily u) (simpleSpectrumFamily u) - simpleOptimalTraceLog u

theorem simpleRelativeEntropyValue_is_separable_minimum {u : ℝ} (hu : SimpleParameter u) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy (simpleSpectrumFamily u)) {B : Operator | isSeparable B} A ∧
      operatorCrossEntropy (simpleSpectrumFamily u) A = ((-simpleOptimalTraceLog u : ℝ) : EReal) ∧
      simpleRelativeEntropyValue u =
        traceLog (simpleSpectrumFamily u) (simpleSpectrumFamily u) -
          traceLog (simpleSpectrumFamily u) A := by
  let q := simpleOptimizer u
  let A := affineState pauliBasis q
  obtain ⟨hq,hmin⟩ := simpleOptimizer_spec hu
  obtain ⟨ha,ham⟩ := operatorCrossEntropy_separable_min_of_chart hq hmin
  have hp := simpleOptimizer_positive hu
  have hρ := positiveSemidefinite_iff_matrix.mp ((simpleSpectrumFamily_density hu).1)
  refine ⟨A,ha,ham,?_,rfl⟩
  unfold operatorCrossEntropy
  rw [pauliCoordinates_affinePauli,extendedEntropyObjective_strict hρ hp]
  rfl

theorem simpleRelativeEntropyValue_analyticAt {u : ℝ} (hu : SimpleParameter u) :
    AnalyticAt ℝ simpleRelativeEntropyValue u := by
  let a (k : Fin 3) := repeatedInputLambda_analyticAt k u
  let l (k : Fin 3) := (a k).log (repeatedInputLambda_pos (simpleParameter_is_repeated hu) k)
  have two : AnalyticAt ℝ (fun _ : ℝ => (2:ℝ)) u := analyticAt_const
  have hh := (((a 0).mul (l 0)).add ((a 1).mul (l 1))).add ((two.mul (a 2)).mul (l 2))
  apply ((hh.add analyticAt_const).sub (simpleOptimalTraceLog_analyticAt hu)).congr
  have ho : IsOpen {v | SimpleParameter v} := isOpen_Ioo
  filter_upwards [ho.mem_nhds hu] with v hv
  have hs := repeatedFamily_selfTraceLog_explicit (p:=1/4) (by norm_num)
    (repeatedInputRadius_range (simpleParameter_is_repeated hv)).1
    (repeatedInputRadius_range (simpleParameter_is_repeated hv)).2 (repeatedInputRadius_sq v).symm
  unfold simpleRelativeEntropyValue
  rw [simpleInput_selfTraceLog_eq_repeated_add hv,repeatedSpectrumFamily,hs]
  rfl

theorem simpleMeromorphicEntropy_represents {u : ℝ} (hu : SimpleParameter u) :
    simpleMeromorphicEntropy hu =
      meromorphicGerm simpleRelativeEntropyValue (simpleRelativeEntropyValue_analyticAt hu).meromorphicAt := by
  apply Subtype.ext
  change (((fun v : ℝ => repeatedInputLambda 0 v * Real.log (repeatedInputLambda 0 v) +
    repeatedInputLambda 1 v * Real.log (repeatedInputLambda 1 v) +
    2*repeatedInputLambda 2 v * Real.log (repeatedInputLambda 2 v) +
    simpleInputSelfCorrection-simpleOptimalTraceLog v) : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ) =
      (simpleRelativeEntropyValue : Germ (𝓝[≠] u) ℝ)
  apply Germ.coe_eq.mpr
  filter_upwards [simpleParameter_eventually hu] with v hv
  have hs := repeatedFamily_selfTraceLog_explicit (p:=1/4) (by norm_num)
    (repeatedInputRadius_range (simpleParameter_is_repeated hv)).1
    (repeatedInputRadius_range (simpleParameter_is_repeated hv)).2 (repeatedInputRadius_sq v).symm
  unfold simpleRelativeEntropyValue
  rw [simpleInput_selfTraceLog_eq_repeated_add hv,repeatedSpectrumFamily,hs]
  rfl

theorem simpleEntropy_excluded_from_closed_Liouvillian_towers {u : ℝ}
    (hu : SimpleParameter u) (hd : deriv simpleOptimumY u ≠ 0)
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hG : ClosedLiouvillianReach Differential.deriv (optimizerInputClosure u) G) :
    optimizerAmbientMap u (simpleMeromorphicEntropy hu) ∉ G := by
  let j := optimizerAmbientMap u
  let hv := simpleParameter_is_repeated hu
  let t (k : Fin 3) := j (repeatedMeromorphicLogLambda hv k)
  intro hEntropy
  obtain ⟨G₁,hG₁,h₀,hT₁⟩ := hG.append_primitive (repeatedInputLogLambda_deriv_mem_tower hv hG 0)
  obtain ⟨G₂,hG₂,h₁,hT₂⟩ := hT₁.append_primitive (repeatedInputLogLambda_deriv_mem_tower hv hT₁ 1)
  obtain ⟨G₃,hG₃,h₂,hT₃⟩ := hT₂.append_primitive (repeatedInputLogLambda_deriv_mem_tower hv hT₂ 2)
  have hE := hG₃ (hG₂ (hG₁ hEntropy))
  change j (simpleMeromorphicEntropy hu) ∈ G₃ at hE
  unfold simpleMeromorphicEntropy simpleEvenSelfTraceGerm at hE
  simp only [map_add,map_sub,map_mul,map_ofNat] at hE
  let sum := j (repeatedMeromorphicLambda u 0)*t 0 + j (repeatedMeromorphicLambda u 1)*t 1 +
    2*j (repeatedMeromorphicLambda u 2)*t 2
  have hsum : sum ∈ G₃ := by
    refine G₃.add_mem (G₃.add_mem ?_ ?_) ?_
    · exact G₃.mul_mem (repeatedInputLambda_mem_tower hT₃ 0) (hG₃ (hG₂ h₀))
    · exact G₃.mul_mem (repeatedInputLambda_mem_tower hT₃ 1) (hG₃ h₁)
    · exact G₃.mul_mem (G₃.mul_mem (by simp) (repeatedInputLambda_mem_tower hT₃ 2)) h₂
  have hconst : j (algebraMap ℝ (RealMeromorphicGerm u) simpleInputSelfCorrection) ∈ G₃ := by
    rw [j.commutes,IsScalarTower.algebraMap_apply ℝ ℂ]
    exact G₃.algebraMap_mem _
  have hM : j (simpleMeromorphicM hu) ∈ G₃ := by
    let c := j (algebraMap ℝ (RealMeromorphicGerm u) simpleInputSelfCorrection)
    change sum+c-j (simpleMeromorphicM hu) ∈ G₃ at hE
    have hh := G₃.sub_mem (G₃.add_mem hsum hconst) hE
    rwa [sub_sub_cancel] at hh
  exact simpleOptimalTraceLog_excluded_from_tower hu hd hT₃ hM

theorem simpleEntropy_no_closed_Liouvillian_representation_on_interval
    {a b : ℝ} (hab : a<b) (hS : ∀ u ∈ Ioo a b, SimpleParameter u) :
    ∃ u ∈ Ioo a b, ∃ hu : SimpleParameter u,
      ∀ G : IntermediateField ℂ (AlgebraicGermField u),
        ClosedLiouvillianReach Differential.deriv (optimizerInputClosure u) G →
        optimizerAmbientMap u (meromorphicGerm simpleRelativeEntropyValue
          (simpleRelativeEntropyValue_analyticAt hu).meromorphicAt) ∉ G := by
  obtain ⟨u,hu,hd⟩ := simpleOptimumY_regular_in_interval hab hS
  refine ⟨u,hu,hS u hu,fun G hG => ?_⟩
  rw [← simpleMeromorphicEntropy_represents (hS u hu)]
  exact simpleEntropy_excluded_from_closed_Liouvillian_towers (hS u hu) hd hG

end Vienna08
