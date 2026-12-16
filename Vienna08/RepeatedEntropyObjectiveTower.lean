module
public import Vienna08.RepeatedSelfTraceLog
public import Vienna08.ClosedLiouvillianAppend
public import Vienna08.SeparableRecovery

@[expose] public section

open Filter Set Differential
open scoped Topology RatFunc

namespace Vienna08

theorem repeatedOptimalTraceLog_analyticAt {u : ℝ} (hu : RepeatedParameter u) :
    AnalyticAt ℝ repeatedOptimalTraceLog u := by
  let z := repeatedOptimumZ
  have dom := (repeatedOptimumZ_spec hu).1
  have h0 := ((analyticAt_id (𝕜 := ℝ) (z := u)).prod
    (repeatedOptimumZ_analyticAt hu))
  have h := AnalyticAt.comp (f := fun t : ℝ => (t,z t)) (x := u)
    (repeatedTraceLog_analyticAt u (z u).1 (z u).2 dom.1 dom.2) h0
  apply h.congr
  have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  filter_upwards [show ∀ᶠ t in 𝓝 u, RepeatedParameter t from ho.mem_nhds hu] with t ht
  change traceLog (repeatedSpectrumFamily t)
    (rho (z t).1 0 (z t).1 (z t).2) = repeatedOptimalTraceLog t
  rw [repeatedOptimalTraceLog,(repeatedOptimumZ_spec ht).2]

noncomputable def repeatedMeromorphicM {u : ℝ} (hu : RepeatedParameter u) :
    RealMeromorphicGerm u :=
  meromorphicGerm repeatedOptimalTraceLog (repeatedOptimalTraceLog_analyticAt hu).meromorphicAt

theorem repeatedMeromorphicB_from_M {u : ℝ} (hu : RepeatedParameter u) :
    repeatedMeromorphicB hu =
      (1+algebraMap ℝ (RealMeromorphicGerm u) (1/4))*(repeatedMeromorphicM hu)′ := by
  apply Subtype.ext
  change (repeatedActualB : Germ (𝓝[≠] u) ℝ) =
    (((fun t : ℝ => 1+1/4) * deriv repeatedOptimalTraceLog : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ)
  apply Germ.coe_eq.mpr
  have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  exact (eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hu)).mono fun t ht =>
    repeatedActualB_envelope ht

noncomputable def repeatedMeromorphicLambda (u : ℝ) (k : Fin 3) : RealMeromorphicGerm u :=
  meromorphicGerm (repeatedInputLambda k) (repeatedInputLambda_analyticAt k u).meromorphicAt

noncomputable def repeatedMeromorphicLogLambda {u : ℝ} (hu : RepeatedParameter u)
    (k : Fin 3) : RealMeromorphicGerm u :=
  meromorphicGerm (fun t => Real.log (repeatedInputLambda k t))
    (((repeatedInputLambda_analyticAt k u).log (repeatedInputLambda_pos hu k)).meromorphicAt)

theorem repeatedMeromorphicLambda_log_deriv {u : ℝ} (hu : RepeatedParameter u) (k : Fin 3) :
    (repeatedMeromorphicLogLambda hu k)′ =
      (repeatedMeromorphicLambda u k)′ / repeatedMeromorphicLambda u k := by
  let f := repeatedInputLambda k
  have hf := (repeatedInputLambda_analyticAt k u).meromorphicAt
  have hn : ∀ᶠ t in 𝓝[≠] u, f t ≠ 0 := by
    have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
    exact (eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hu)).mono fun t ht =>
      (repeatedInputLambda_pos ht k).ne'
  have hfl := ((repeatedInputLambda_analyticAt k u).log (repeatedInputLambda_pos hu k)).meromorphicAt
  change meromorphicGerm (deriv (fun t => Real.log (f t))) hfl.deriv =
    meromorphicGerm (deriv f) hf.deriv / meromorphicGerm f hf
  rw [show meromorphicGerm (deriv f) hf.deriv / meromorphicGerm f hf =
      meromorphicGerm (deriv f / f) (hf.deriv.div hf) from (meromorphicGerm_div hf.deriv hf hn).symm]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hu)] with t ht
  exact (((repeatedInputLambda_analyticAt k t).differentiableAt.hasDerivAt).log
    (repeatedInputLambda_pos ht k).ne').deriv

noncomputable def repeatedInputRadiusGerm (u : ℝ) : RealMeromorphicGerm u :=
  meromorphicGerm repeatedInputRadius
    ((AnalyticAt.comp (f := fun t : ℝ => t^2+(1/2)^2) (x := u)
      (realSqrt_analyticAt_of_pos (by positivity)) ((analyticAt_id.pow 2).add analyticAt_const)).meromorphicAt)

theorem repeatedInputRadiusGerm_sq (u : ℝ) :
    repeatedInputRadiusGerm u ^ 2 =
      realParameterGerm u ^ 2 + (algebraMap ℝ (RealMeromorphicGerm u) (1/2))^2 := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall repeatedInputRadius_sq

theorem repeatedMeromorphicLambda_formulas (u : ℝ) :
    let R := repeatedInputRadiusGerm u
    let j := algebraMap ℝ (RealMeromorphicGerm u)
    let d := j (2*(1+1/4))
    repeatedMeromorphicLambda u 0 = (1+R)/d ∧
      repeatedMeromorphicLambda u 1 = (1-R)/d ∧ repeatedMeromorphicLambda u 2 = j (1/4)/d := by
  let r := repeatedInputRadius
  let hf := (AnalyticAt.comp (f := fun t : ℝ => t^2+(1/2)^2) (x := u)
    (realSqrt_analyticAt_of_pos (by positivity)) ((analyticAt_id.pow 2).add analyticAt_const)).meromorphicAt
  let c := 2*(1+(1/4 : ℝ))
  have hc : c ≠ 0 := by norm_num [c]
  have hd : MeromorphicAt (fun _ : ℝ => c) u := MeromorphicAt.const c u
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] u, (fun _ : ℝ => c) t ≠ 0 :=
    Eventually.of_forall fun _ => hc
  refine ⟨?_,?_,?_⟩
  · exact meromorphicGerm_div ((MeromorphicAt.const 1 u).add hf) hd hne
  · exact meromorphicGerm_div ((MeromorphicAt.const 1 u).sub hf) hd hne
  · exact meromorphicGerm_div (MeromorphicAt.const (1/4 : ℝ) u) hd hne

noncomputable def repeatedRelativeEntropyValue (u : ℝ) :=
  traceLog (repeatedSpectrumFamily u) (repeatedSpectrumFamily u) - repeatedOptimalTraceLog u

noncomputable def repeatedMeromorphicEntropy {u : ℝ} (hu : RepeatedParameter u) :
    RealMeromorphicGerm u :=
  repeatedMeromorphicLambda u 0 * repeatedMeromorphicLogLambda hu 0 +
    repeatedMeromorphicLambda u 1 * repeatedMeromorphicLogLambda hu 1 +
    2*repeatedMeromorphicLambda u 2 * repeatedMeromorphicLogLambda hu 2 -
    repeatedMeromorphicM hu

theorem repeatedRelativeEntropyValue_analyticAt {u : ℝ} (hu : RepeatedParameter u) :
    AnalyticAt ℝ repeatedRelativeEntropyValue u := by
  have a (k : Fin 3) : AnalyticAt ℝ (repeatedInputLambda k) u :=
    repeatedInputLambda_analyticAt k u
  have l (k : Fin 3) : AnalyticAt ℝ (fun t => Real.log (repeatedInputLambda k t)) u :=
    (a k).log (repeatedInputLambda_pos hu k)
  have two : AnalyticAt ℝ (fun _ : ℝ => (2 : ℝ)) u := analyticAt_const
  have h := (((a 0).mul (l 0)).add ((a 1).mul (l 1))).add
    ((two.mul (a 2)).mul (l 2))
  apply (h.sub (repeatedOptimalTraceLog_analyticAt hu)).congr
  have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  filter_upwards [show ∀ᶠ t in 𝓝 u, RepeatedParameter t from ho.mem_nhds hu] with t ht
  have hs := repeatedFamily_selfTraceLog_explicit (p := 1/4)
    (by norm_num) (repeatedInputRadius_range ht).1 (repeatedInputRadius_range ht).2
    (repeatedInputRadius_sq t).symm
  exact congrArg (fun w => w-repeatedOptimalTraceLog t) hs.symm

theorem repeatedMeromorphicEntropy_represents {u : ℝ} (hu : RepeatedParameter u) :
    repeatedMeromorphicEntropy hu =
      meromorphicGerm repeatedRelativeEntropyValue (repeatedRelativeEntropyValue_analyticAt hu).meromorphicAt := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hu)] with t ht
  have hs := repeatedFamily_selfTraceLog_explicit (p := 1/4)
    (by norm_num) (repeatedInputRadius_range ht).1 (repeatedInputRadius_range ht).2
    (repeatedInputRadius_sq t).symm
  exact congrArg (fun w => w-repeatedOptimalTraceLog t) hs.symm

theorem repeatedInputLambda_mem_tower {u : ℝ}
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hG : ClosedLiouvillianReach Differential.deriv (optimizerInputClosure u) G) (k : Fin 3) :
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

theorem repeatedInputLogLambda_deriv_mem_tower {u : ℝ} (hu : RepeatedParameter u)
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hG : ClosedLiouvillianReach Differential.deriv (optimizerInputClosure u) G) (k : Fin 3) :
    (optimizerAmbientMap u (repeatedMeromorphicLogLambda hu k))′ ∈ G := by
  let j := optimizerAmbientMap u
  have he : ∀ a, (j a)′ = j a′ := fun a =>
    (DifferentialAlgebra.deriv_algebraMap (A := RealMeromorphicGerm u) (B := AlgebraicGermField u) a)
  change (j (repeatedMeromorphicLogLambda hu k))′ ∈ G
  rw [he,repeatedMeromorphicLambda_log_deriv,map_div₀,← he]
  exact G.div_mem (hG.stable _ (repeatedInputLambda_mem_tower hG k))
    (repeatedInputLambda_mem_tower hG k)

/-- Non-Liouvillian obstruction for the actual repeated-spectrum
relative entropy germ, expressed as membership in the explicit finite
closed primitive/exponential tower from the rational input. -/
theorem repeatedEntropy_excluded_from_closed_Liouvillian_towers {u : ℝ}
    (hu : RepeatedParameter u) (hd : deriv repeatedOptimumY u ≠ 0)
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hG : ClosedLiouvillianReach Differential.deriv (optimizerInputClosure u) G) :
    optimizerAmbientMap u (repeatedMeromorphicEntropy hu) ∉ G := by
  let j := optimizerAmbientMap u
  let t (k : Fin 3) := j (repeatedMeromorphicLogLambda hu k)
  intro hEntropy
  obtain ⟨G₁,hG₁,h₀,hT₁⟩ := hG.append_primitive (repeatedInputLogLambda_deriv_mem_tower hu hG 0)
  obtain ⟨G₂,hG₂,h₁,hT₂⟩ := hT₁.append_primitive (repeatedInputLogLambda_deriv_mem_tower hu hT₁ 1)
  obtain ⟨G₃,hG₃,h₂,hT₃⟩ := hT₂.append_primitive (repeatedInputLogLambda_deriv_mem_tower hu hT₂ 2)
  have hE := hG₃ (hG₂ (hG₁ hEntropy))
  change j (repeatedMeromorphicEntropy hu) ∈ G₃ at hE
  unfold repeatedMeromorphicEntropy at hE
  simp only [map_add,map_sub,map_mul,map_ofNat] at hE
  let sum := j (repeatedMeromorphicLambda u 0)*t 0 + j (repeatedMeromorphicLambda u 1)*t 1 +
    2*j (repeatedMeromorphicLambda u 2)*t 2
  have hsum : sum ∈ G₃ := by
    refine G₃.add_mem (G₃.add_mem ?_ ?_) ?_
    · exact G₃.mul_mem (repeatedInputLambda_mem_tower hT₃ 0) (hG₃ (hG₂ h₀))
    · exact G₃.mul_mem (repeatedInputLambda_mem_tower hT₃ 1) (hG₃ h₁)
    · exact G₃.mul_mem (G₃.mul_mem (by simp) (repeatedInputLambda_mem_tower hT₃ 2)) h₂
  have hM : j (repeatedMeromorphicM hu) ∈ G₃ := by
    change sum-j (repeatedMeromorphicM hu) ∈ G₃ at hE
    have hh := G₃.sub_mem hsum hE
    rwa [sub_sub_cancel] at hh
  apply repeatedOptimizer_slope_excluded_from_tower hu hd hT₃
  change j (repeatedMeromorphicB hu) ∈ G₃
  rw [repeatedMeromorphicB_from_M,map_mul,map_add,map_one,j.commutes,
    IsScalarTower.algebraMap_apply ℝ ℂ,
    show j (repeatedMeromorphicM hu)′ = (j (repeatedMeromorphicM hu))′
      from (DifferentialAlgebra.deriv_algebraMap (A := RealMeromorphicGerm u) (B := AlgebraicGermField u) _).symm]
  exact G₃.mul_mem (G₃.add_mem G₃.one_mem (G₃.algebraMap_mem _)) (hT₃.stable _ hM)

theorem repeatedRelativeEntropyValue_is_separable_minimum {u : ℝ} (hu : RepeatedParameter u) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy (repeatedSpectrumFamily u)) {B : Operator | isSeparable B} A ∧
      operatorCrossEntropy (repeatedSpectrumFamily u) A = ((-repeatedOptimalTraceLog u : ℝ) : EReal) ∧
      repeatedRelativeEntropyValue u =
        traceLog (repeatedSpectrumFamily u) (repeatedSpectrumFamily u) -
          traceLog (repeatedSpectrumFamily u) A := by
  let q := repeatedOptimizer u
  let A := affineState pauliBasis q
  obtain ⟨hq,hmin⟩ := repeatedOptimizer_spec hu
  obtain ⟨ha,ham⟩ := operatorCrossEntropy_separable_min_of_chart hq hmin
  have hp := repeatedOptimizer_positive hu
  have hρ := positiveSemidefinite_iff_matrix.mp ((repeatedSpectrumFamily_density hu).1)
  refine ⟨A,ha,ham,?_,rfl⟩
  unfold operatorCrossEntropy
  rw [pauliCoordinates_affinePauli,extendedEntropyObjective_strict hρ hp]
  rfl

theorem repeatedOptimumY_regular_in_admissible_interval {a b : ℝ} (hab : a < b)
    (hS : ∀ t ∈ Set.Ioo a b, RepeatedParameter t) :
    ∃ u ∈ Set.Ioo a b, deriv repeatedOptimumY u ≠ 0 := by
  let S := Set.Ioo a b
  have ho : IsOpen S := isOpen_Ioo
  have hcon : IsPreconnected S := isPreconnected_Ioo
  let x := (2*a+b)/3
  let y := (a+2*b)/3
  have hx : x ∈ S := by change a < (2*a+b)/3 ∧ (2*a+b)/3 < b; constructor <;> linarith
  have hy : y ∈ S := by change a < (a+2*b)/3 ∧ (a+2*b)/3 < b; constructor <;> linarith
  have hxy : x ≠ y := by intro h; dsimp [x,y] at h; linarith
  change ∃ u ∈ S, deriv repeatedOptimumY u ≠ 0
  by_contra! h
  apply repeatedOptimumY_not_constant hS hcon ⟨x,hx,y,hy,hxy⟩
  have hdiff : DifferentiableOn ℝ repeatedOptimumY S := fun u hu =>
    (repeatedOptimumY_analyticAt (hS u hu)).differentiableAt.differentiableWithinAt
  exact ⟨repeatedOptimumY x, fun u hu =>
    ho.is_const_of_deriv_eq_zero hcon hdiff (fun t ht => h t ht) hu hx⟩

/-- A local witness on every admissible interval: the actual optimized
relative entropy has no finite closed Liouvillian tower representation
in the algebraic meromorphic germ ambient at that point. -/
theorem repeatedEntropy_no_closed_Liouvillian_representation_on_interval
    {a b : ℝ} (hab : a < b) (hS : ∀ t ∈ Set.Ioo a b, RepeatedParameter t) :
    ∃ u ∈ Set.Ioo a b, ∃ hu : RepeatedParameter u,
      ∀ G : IntermediateField ℂ (AlgebraicGermField u),
        ClosedLiouvillianReach Differential.deriv (optimizerInputClosure u) G →
          optimizerAmbientMap u
            (meromorphicGerm repeatedRelativeEntropyValue
              (repeatedRelativeEntropyValue_analyticAt hu).meromorphicAt) ∉ G := by
  obtain ⟨u,hu,hd⟩ := repeatedOptimumY_regular_in_admissible_interval hab hS
  refine ⟨u,hu,hS u hu,fun G hG => ?_⟩
  rw [← repeatedMeromorphicEntropy_represents (hS u hu)]
  exact repeatedEntropy_excluded_from_closed_Liouvillian_towers (hS u hu) hd hG

end Vienna08
