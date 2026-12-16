module
public import Vienna08.SimpleEntropyObjectiveTower
public import Vienna08.SimpleMixedTower

@[expose] public section
open Set Differential
open scoped Topology RatFunc
namespace Vienna08

theorem repeatedInputLambda_mem_mixed_tower {u : ℝ}
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hG : ClosedMixedReach Differential.deriv (optimizerInputClosure u) G) (k : Fin 3) :
    optimizerAmbientMap u (repeatedMeromorphicLambda u k) ∈ G := by
  letI : IsAlgClosed G := hG.closed
  let j := optimizerAmbientMap u
  let r := j (repeatedInputRadiusGerm u)
  have hc (c : ℝ) : j (algebraMap ℝ (RealMeromorphicGerm u) c) ∈ G := by
    rw [j.commutes,IsScalarTower.algebraMap_apply ℝ ℂ (AlgebraicGermField u)]
    exact G.algebraMap_mem _
  have hR : r ∈ G := by
    apply mem_intermediate_of_square G
    have he := congrArg j (repeatedInputRadiusGerm_sq u)
    simp only [map_pow,map_add] at he
    change r^2 = optimizerInput u^2 + (j (algebraMap ℝ (RealMeromorphicGerm u) (1/2)))^2 at he
    rw [he,pow_two,pow_two]
    exact G.add_mem (G.mul_mem (hG.le (optimizerInput_mem_closure u)) (hG.le (optimizerInput_mem_closure u)))
      (G.mul_mem (hc (1/2)) (hc (1/2)))
  obtain ⟨h0,h1,h2⟩ := repeatedMeromorphicLambda_formulas u
  change j (repeatedMeromorphicLambda u k) ∈ G
  rcases chartFinThree k with rfl|rfl|rfl
  · rw [h0,map_div₀,map_add,map_one]
    exact G.div_mem (G.add_mem G.one_mem hR) (hc _)
  · rw [h1,map_div₀,map_sub,map_one]
    exact G.div_mem (G.sub_mem G.one_mem hR) (hc _)
  · rw [h2,map_div₀]
    exact G.div_mem (hc _) (hc _)

theorem repeatedInputLogLambda_deriv_mem_mixed_tower {u : ℝ} (hu : RepeatedParameter u)
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hG : ClosedMixedReach Differential.deriv (optimizerInputClosure u) G) (k : Fin 3) :
    (optimizerAmbientMap u (repeatedMeromorphicLogLambda hu k))′ ∈ G := by
  let j := optimizerAmbientMap u
  have he : ∀ a, (j a)′ = j a′ := fun a =>
    (DifferentialAlgebra.deriv_algebraMap (A := RealMeromorphicGerm u) (B := AlgebraicGermField u) a)
  change (j (repeatedMeromorphicLogLambda hu k))′ ∈ G
  rw [he,repeatedMeromorphicLambda_log_deriv,map_div₀,← he]
  exact G.div_mem (hG.stable _ (repeatedInputLambda_mem_mixed_tower hG k))
    (repeatedInputLambda_mem_mixed_tower hG k)


theorem simpleOptimalTraceLog_excluded_from_mixed_tower {u : ℝ}
    (hu : SimpleParameter u) (hd : deriv simpleOptimumY u ≠ 0)
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hG : ClosedMixedReach Differential.deriv (optimizerInputClosure u) G) :
    optimizerAmbientMap u (simpleMeromorphicM hu) ∉ G := by
  intro hM
  letI : IsAlgClosed G := hG.closed
  letI : CharZero G := charZero_of_injective_algebraMap (algebraMap ℂ G).injective
  let j := optimizerAmbientMap u
  let U : G := ⟨optimizerInput u, hG.le (optimizerInput_mem_closure u)⟩
  let t := simpleAmbientChart hu
  let b := j (simpleGerm_b hu)
  have hUT : Transcendental ℂ U := fun h =>
    algebraicGerm_parameter_transcendental u (h.algHom G.val)
  have ht : Transcendental G t := fun h =>
    simpleAmbient_chart_excluded_from_mixed_tower hu hd hG (mem_intermediate_of_isAlgebraic G h)
  obtain ⟨hz,hw,hb,hr,_,_,_⟩ := simpleAmbient_branch hu
  have hs : Transcendental G (simpleCurveSlope (optimizerInput u) (simpleHypZ t) (simpleHypW t) b) :=
    simpleActual_slope_transcendental hUT ht hb
  apply hs
  have hmem : simpleCurveSlope (optimizerInput u) (simpleHypZ t) (simpleHypW t) b ∈ G := by
    have he := congrArg j (simpleMeromorphic_scaled_deriv_slope hu)
    change j ((5/4)*(simpleMeromorphicM hu)′) = _ at he
    simp only [simpleCurveSlope,map_div₀,map_mul,map_sub,map_pow,map_ofNat,map_one,
      optimizerInput,j] at he
    rw [← hz,← hw] at he
    change _ = simpleCurveSlope (optimizerInput u) (simpleHypZ t) (simpleHypW t) b at he
    rw [← he]
    have hD : j (simpleMeromorphicM hu)′ = (j (simpleMeromorphicM hu))′ :=
      (DifferentialAlgebra.deriv_algebraMap (A:=RealMeromorphicGerm u) (B:=AlgebraicGermField u) _).symm
    rw [hD]
    exact G.mul_mem (G.div_mem (G.natCast_mem _) (G.natCast_mem _)) (hG.stable _ hM)
  exact isAlgebraic_algebraMap (⟨_,hmem⟩:G)

theorem simpleEntropy_excluded_from_closed_mixed_towers {u : ℝ}
    (hu : SimpleParameter u) (hd : deriv simpleOptimumY u ≠ 0)
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hG : ClosedMixedReach Differential.deriv (optimizerInputClosure u) G) :
    optimizerAmbientMap u (simpleMeromorphicEntropy hu) ∉ G := by
  let j := optimizerAmbientMap u
  let hv := simpleParameter_is_repeated hu
  let t (k : Fin 3) := j (repeatedMeromorphicLogLambda hv k)
  intro hEntropy
  obtain ⟨G₁,hG₁,h₀,hT₁⟩ := hG.append_primitive (repeatedInputLogLambda_deriv_mem_mixed_tower hv hG 0)
  obtain ⟨G₂,hG₂,h₁,hT₂⟩ := hT₁.append_primitive (repeatedInputLogLambda_deriv_mem_mixed_tower hv hT₁ 1)
  obtain ⟨G₃,hG₃,h₂,hT₃⟩ := hT₂.append_primitive (repeatedInputLogLambda_deriv_mem_mixed_tower hv hT₂ 2)
  have hE := hG₃ (hG₂ (hG₁ hEntropy))
  change j (simpleMeromorphicEntropy hu) ∈ G₃ at hE
  unfold simpleMeromorphicEntropy simpleEvenSelfTraceGerm at hE
  simp only [map_add,map_sub,map_mul,map_ofNat] at hE
  let sum := j (repeatedMeromorphicLambda u 0)*t 0 + j (repeatedMeromorphicLambda u 1)*t 1 +
    2*j (repeatedMeromorphicLambda u 2)*t 2
  have hsum : sum ∈ G₃ := by
    refine G₃.add_mem (G₃.add_mem ?_ ?_) ?_
    · exact G₃.mul_mem (repeatedInputLambda_mem_mixed_tower hT₃ 0) (hG₃ (hG₂ h₀))
    · exact G₃.mul_mem (repeatedInputLambda_mem_mixed_tower hT₃ 1) (hG₃ h₁)
    · exact G₃.mul_mem (G₃.mul_mem (by simp) (repeatedInputLambda_mem_mixed_tower hT₃ 2)) h₂
  have hconst : j (algebraMap ℝ (RealMeromorphicGerm u) simpleInputSelfCorrection) ∈ G₃ := by
    rw [j.commutes,IsScalarTower.algebraMap_apply ℝ ℂ]
    exact G₃.algebraMap_mem _
  have hM : j (simpleMeromorphicM hu) ∈ G₃ := by
    let c := j (algebraMap ℝ (RealMeromorphicGerm u) simpleInputSelfCorrection)
    change sum+c-j (simpleMeromorphicM hu) ∈ G₃ at hE
    have hh := G₃.sub_mem (G₃.add_mem hsum hconst) hE
    rwa [sub_sub_cancel] at hh
  exact simpleOptimalTraceLog_excluded_from_mixed_tower hu hd hT₃ hM

theorem manuscriptTheoremTwo
    {a b : ℝ} (hab : a<b) (hS : ∀ u ∈ Ioo a b, SimpleParameter u) :
    ∃ u ∈ Ioo a b, ∃ hu : SimpleParameter u,
      ∀ G : IntermediateField ℂ (AlgebraicGermField u),
        ClosedMixedReach Differential.deriv (optimizerInputClosure u) G →
        optimizerAmbientMap u (meromorphicGerm simpleRelativeEntropyValue
          (simpleRelativeEntropyValue_analyticAt hu).meromorphicAt) ∉ G := by
  obtain ⟨u,hu,hd⟩ := simpleOptimumY_regular_in_interval hab hS
  refine ⟨u,hu,hS u hu,fun G hG => ?_⟩
  rw [← simpleMeromorphicEntropy_represents (hS u hu)]
  exact simpleEntropy_excluded_from_closed_mixed_towers (hS u hu) hd hG


#print axioms manuscriptTheoremTwo
end Vienna08
