module
public import Vienna08.RepeatedObjectiveAnalytic
@[expose] public section
open Filter Set
open scoped Topology
namespace Vienna08
set_option maxHeartbeats 850000

noncomputable def repeatedAffineObjective (z : ℝ × (ℝ × ℝ)) : ℝ :=
  -traceLog (repeatedSpectrumFamily z.1) (repeatedAffineDensity z.2)

theorem repeatedAffineObjective_analyticAt {u x s : ℝ} (hx : 0 < x) (hxs : x^2+s^2 < 1) :
    AnalyticAt ℝ repeatedAffineObjective (u,repeatedProjectiveToAffine (x,s)) := by
  let w := (u,repeatedProjectiveToAffine (x,s))
  let k := fun z : ℝ × (ℝ × ℝ) => (z.1,repeatedAffineToProjective z.2)
  let T := fun z : ℝ × (ℝ × ℝ) =>
    traceLog (repeatedSpectrumFamily z.1) (rho z.2.1 0 z.2.1 z.2.2)
  have hb : w.2.1 < 1 := by
    change x/(1+x)<1
    apply (div_lt_one (by linarith)).mpr
    linarith
  have hk0 : k w = (u,(x,s)) := by
    change (u,repeatedAffineToProjective (repeatedProjectiveToAffine (x,s))) = _
    rw [repeatedProjectiveAffine_inverse (z := (x,s)) hx]
  have hX : AnalyticAt ℝ (fun y : ℝ × (ℝ × ℝ) => y.2.1) w :=
    AnalyticAt.comp (f := Prod.snd) (x := w) analyticAt_fst analyticAt_snd
  have hS : AnalyticAt ℝ (fun y : ℝ × (ℝ × ℝ) => y.2.2) w :=
    AnalyticAt.comp (f := Prod.snd) (x := w) analyticAt_snd analyticAt_snd
  have hD : AnalyticAt ℝ (fun y : ℝ × (ℝ × ℝ) => 1-y.2.1) w := analyticAt_const.sub hX
  have hn : 1-w.2.1 ≠ 0 := by linarith
  have hk : AnalyticAt ℝ k w :=
    analyticAt_fst.prod ((hX.div hD hn).prod (hS.div hD hn))
  have hT : AnalyticAt ℝ T (k w) := by rw [hk0]; exact repeatedTraceLog_analyticAt u x s hx hxs
  apply (hT.comp hk).neg.congr
  have hb' : ∀ᶠ z in 𝓝 w, z.2.1 < 1 :=
    hX.continuousAt.tendsto.eventually (eventually_lt_nhds hb)
  have hpos : (k w).2.1 > 0 := by rw [hk0]; exact hx
  have hkk : ContinuousAt (fun z => (k z).2.1) w :=
    continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp hk.continuousAt)
  filter_upwards [hb',hkk.tendsto.eventually (eventually_gt_nhds hpos)] with z hz hz'
  have hs : repeatedProjectiveToAffine (k z).2 = z.2 :=
    repeatedAffineProjective_inverse hz
  have he := repeatedAffineDensity_ofProjective (s := (k z).2.2) hz'
  rw [hs] at he
  change -traceLog (repeatedSpectrumFamily z.1) (rho (k z).2.1 0 (k z).2.1 (k z).2.2) =
    -traceLog (repeatedSpectrumFamily z.1) (repeatedAffineDensity z.2)
  rw [he]

noncomputable def repeatedAffineGradient (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  let D := fderiv ℝ repeatedAffineObjective z
  (D (0,(1,0)), D (0,(0,1)))

theorem repeatedAffineGradient_analyticAt {u x s : ℝ} (hx : 0 < x) (hxs : x^2+s^2 < 1) :
    AnalyticAt ℝ repeatedAffineGradient (u,repeatedProjectiveToAffine (x,s)) := by
  let z := (u,repeatedProjectiveToAffine (x,s))
  have hD : AnalyticAt ℝ (fderiv ℝ repeatedAffineObjective) z :=
    (repeatedAffineObjective_analyticAt hx hxs).fderiv
  let E := ℝ × (ℝ × ℝ)
  let e₁ : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0,(1,0))
  let e₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0,(0,1))
  change AnalyticAt ℝ
    (fun w => (e₁ (fderiv ℝ repeatedAffineObjective w),e₂ (fderiv ℝ repeatedAffineObjective w))) z
  exact ((e₁.analyticAt _).comp hD).prod ((e₂.analyticAt _).comp hD)

end Vienna08
