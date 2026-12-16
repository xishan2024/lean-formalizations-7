module
public import Vienna08.SimpleSlopePole
public import Vienna08.RepeatedEntropyObjectiveTower

@[expose] public section

open Filter Set Differential
open scoped Topology RatFunc Differential

namespace Vienna08
set_option maxHeartbeats 1700000

theorem simpleCurveSlope_projective {E : Type*} [Field E] [CharZero E]
    {u R x s : E} (hR : 1+R ≠ 0) (hx : x ≠ 0)
    (hv : (1/2)*s-u*x ≠ 0) :
    simpleCurveSlope u (R/(1+R)) (x/(1+R)) (s/(1+R)) =
      s^2*(R-1/4)/(x*(1+R)*((1/2)*s-u*x)) := by
  have h' : (1/2)*(s/(1+R))-u*(x/(1+R)) ≠ 0 := by
    rw [show (1/2)*(s/(1+R))-u*(x/(1+R))=((1/2)*s-u*x)/(1+R) by ring]
    exact div_ne_zero hv hR
  unfold simpleCurveSlope
  field_simp
  ring

theorem simpleOptimalTraceLog_analyticAt {u : ℝ} (hu : SimpleParameter u) :
    AnalyticAt ℝ simpleOptimalTraceLog u := by
  let a := simpleAffineOptimum
  have ha := simpleAffineOptimum_analyticAt hu
  have hdom := (simpleAffineOptimum_chart hu).1
  have h := AnalyticAt.comp (f := fun t : ℝ => (t,a t)) (x:=u)
    (simpleAffineDomain_objective_analytic (u:=u) hdom)
    ((analyticAt_id (𝕜:=ℝ) (z:=u)).prod ha)
  apply h.neg.congr
  have hopen : IsOpen {v | SimpleParameter v} := isOpen_Ioo
  filter_upwards [hopen.mem_nhds hu] with v hv
  change -(-traceLog (simpleSpectrumFamily v) (simpleAffineDensity (a v))) = simpleOptimalTraceLog v
  rw [neg_neg,(simpleAffineOptimum_chart hv).2.2.2]
  rfl

noncomputable def simpleActualSlope (u : ℝ) : ℝ :=
  let a := simpleAffineOptimum u
  simpleCurveSlope u a.1 a.2.2.1 a.2.2.2

theorem simpleActualSlope_from_envelope {u : ℝ} (hu : SimpleParameter u) :
    simpleActualSlope u = (5/4)*deriv simpleOptimalTraceLog u := by
  obtain ⟨x,η,s,r,hz,heq,hr,hr1,hsq,hs,hvs,hd⟩ := simpleOptimalTraceLog_rational_deriv hu
  let R := x*Real.cosh η
  have hR : 1+R ≠ 0 := by have h := mul_pos hz.1 (Real.cosh_pos η); linarith
  have hRaw : simpleOptimumRaw u = (R,x*Real.sinh η,x,s) := by
    unfold simpleOptimumRaw
    rw [heq]
    exact simpleRawChart_rho hR
  unfold simpleActualSlope simpleAffineOptimum
  rw [hRaw,hd.deriv]
  change simpleCurveSlope u (R/(1+R)) (x/(1+R)) (s/(1+R)) = _
  rw [simpleCurveSlope_projective hR hz.1.ne' hvs]
  ring

noncomputable def simpleMeromorphicM {u : ℝ} (hu : SimpleParameter u) : RealMeromorphicGerm u :=
  meromorphicGerm simpleOptimalTraceLog (simpleOptimalTraceLog_analyticAt hu).meromorphicAt

theorem simpleMeromorphic_scaled_deriv_slope {u : ℝ} (hu : SimpleParameter u) :
    (5/4 : RealMeromorphicGerm u)*(simpleMeromorphicM hu)′ =
      simpleCurveSlope (realParameterGerm u) (simpleGerm_z hu) (simpleGerm_w hu) (simpleGerm_b hu) := by
  let v : ℝ → ℝ := fun t => (simpleAffineOptimum t).1
  let W : ℝ → ℝ := fun t => (simpleAffineOptimum t).2.2.1
  let B : ℝ → ℝ := fun t => (simpleAffineOptimum t).2.2.2
  let A := simpleAffineOptimum_analyticAt hu
  have hv := (AnalyticAt.comp (f := simpleAffineOptimum) (x:=u) analyticAt_fst A).meromorphicAt
  have hW := (AnalyticAt.comp (f := simpleAffineOptimum) (x:=u)
    ((analyticAt_fst.comp analyticAt_snd).comp analyticAt_snd) A).meromorphicAt
  have hB := (AnalyticAt.comp (f := simpleAffineOptimum) (x:=u)
    ((analyticAt_snd.comp analyticAt_snd).comp analyticAt_snd) A).meromorphicAt
  have ht : MeromorphicAt (id : ℝ → ℝ) u := analyticAt_id.meromorphicAt
  have hn : ∀ᶠ a in 𝓝[≠] u, W a*((1/2)*B a-a*W a) ≠ 0 := by
    filter_upwards [simpleParameter_eventually hu] with a ha
    obtain ⟨x,η,s,r,hx,hrs,hRaw,hRad,hr,hr1,hsq,hs,hδ,hm,hc⟩ := simpleOptimumRaw_concrete ha
    have hR : 1+x*Real.cosh η ≠ 0 := by have h := mul_pos hx (Real.cosh_pos η); linarith
    have hvs := (simple_stationary_denominators ha hx hr hr1 hsq hδ hm hc).2
    simp only [W,B,simpleAffineOptimum,hRaw,simpleProjectiveToAffine]
    apply mul_ne_zero (div_ne_zero hx.ne' hR)
    rw [show (1/2)*(s/(1+x*Real.cosh η))-a*(x/(1+x*Real.cosh η))=
      ((1/2)*s-a*x)/(1+x*Real.cosh η) by ring]
    exact div_ne_zero hvs hR
  unfold simpleCurveSlope
  rw [← simpleGerm_c5_4 u,← simpleGerm_c1_4 u,← simpleGerm_c1_2 u]
  have h := meromorphicGerm_div
    ((hB.pow 2).mul (((MeromorphicAt.const (5/4) u).mul hv).sub (MeromorphicAt.const (1/4) u)))
    (hW.mul (((MeromorphicAt.const (1/2) u).mul hB).sub (ht.mul hW))) hn
  convert h using 1
  · apply Subtype.ext
    change (((fun _ : ℝ => (5/4:ℝ))*deriv simpleOptimalTraceLog : ℝ → ℝ) :
      Germ (𝓝[≠] u) ℝ) = (simpleActualSlope : Germ (𝓝[≠] u) ℝ)
    exact Germ.coe_eq.mpr ((simpleParameter_eventually hu).mono fun a ha =>
      (simpleActualSlope_from_envelope ha).symm)
  · congr 1

theorem simpleOptimalTraceLog_excluded_from_tower {u : ℝ}
    (hu : SimpleParameter u) (hd : deriv simpleOptimumY u ≠ 0)
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hG : ClosedLiouvillianReach Differential.deriv (optimizerInputClosure u) G) :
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
    simpleAmbient_chart_excluded_from_tower hu hd hG (mem_intermediate_of_isAlgebraic G h)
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

end Vienna08
