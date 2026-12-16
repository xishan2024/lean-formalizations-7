module
public import Vienna08.SimpleRestrictedAnalytic
public import Vienna08.SimpleActualPoleCoordinates
public import Vienna08.RealMeromorphicGerm

@[expose] public section

open Set Filter
open scoped Topology Differential

namespace Vienna08
set_option maxHeartbeats 1600000

theorem simpleAffineToProjective_analyticAt {a : SimpleAffineCoord} (h : 1-a.1 ≠ 0) :
    AnalyticAt ℝ simpleAffineToProjective a := by
  have hy : AnalyticAt ℝ (fun q : SimpleAffineCoord => q.2.1) a := analyticAt_fst.comp analyticAt_snd
  have hx : AnalyticAt ℝ (fun q : SimpleAffineCoord => q.2.2.1) a :=
    (analyticAt_fst.comp analyticAt_snd).comp analyticAt_snd
  have hs : AnalyticAt ℝ (fun q : SimpleAffineCoord => q.2.2.2) a :=
    (analyticAt_snd.comp analyticAt_snd).comp analyticAt_snd
  have hd : AnalyticAt ℝ (fun q : SimpleAffineCoord => 1-q.1) a :=
    analyticAt_const.sub analyticAt_fst
  exact (analyticAt_fst.div hd h).prod ((hy.div hd h).prod ((hx.div hd h).prod (hs.div hd h)))

theorem simpleAffineOptimum_analyticAt {u : ℝ} (hu : SimpleParameter u) :
    AnalyticAt ℝ simpleAffineOptimum u := by
  apply ((simpleBoundaryLift_analyticAt (simpleRestrictedOptimum u)).comp
    (simpleRestrictedOptimum_analyticAt hu)).congr
  have hopen : IsOpen {v | SimpleParameter v} := isOpen_Ioo
  filter_upwards [hopen.mem_nhds hu] with v hv
  exact simpleRestrictedOptimum_lift hv

theorem simpleOptimumRaw_analyticAt {u : ℝ} (hu : SimpleParameter u) :
    AnalyticAt ℝ simpleOptimumRaw u := by
  have hs : 1-(simpleAffineOptimum u).1 ≠ 0 := (sub_pos.mpr (simpleAffineOptimum_chart hu).1.1).ne'
  apply ((simpleAffineToProjective_analyticAt hs).comp (simpleAffineOptimum_analyticAt hu)).congr
  have hopen : IsOpen {v | SimpleParameter v} := isOpen_Ioo
  filter_upwards [hopen.mem_nhds hu] with v hv
  exact simpleProjectiveAffine_inverse (simpleOptimumRaw_phi_and_stationarity hv).2.2.1

theorem simpleOptimumRadius_analyticAt {u : ℝ} (hu : SimpleParameter u) :
    AnalyticAt ℝ simpleOptimumRadius u := by
  let X := fun a : SimpleAffineCoord => a.2.2.1
  let S := fun a : SimpleAffineCoord => a.2.2.2
  let a := simpleOptimumRaw u
  have hx : 0 < X a := (simpleOptimumRaw_phi_and_stationarity hu).1
  have hX : AnalyticAt ℝ X a := (analyticAt_fst.comp analyticAt_snd).comp analyticAt_snd
  have hS : AnalyticAt ℝ S a := (analyticAt_snd.comp analyticAt_snd).comp analyticAt_snd
  have ha : AnalyticAt ℝ (fun z => repeatedRadius (X z) (S z)) a :=
    AnalyticAt.comp (f:=fun z => (S z)^2+(X z)^2) (realSqrt_analyticAt_of_pos (by positivity))
      ((hS.pow 2).add (hX.pow 2))
  exact AnalyticAt.comp (f:=simpleOptimumRaw) (x:=u) ha (simpleOptimumRaw_analyticAt hu)

noncomputable def simpleOptimumY (u : ℝ) : ℝ := simpleCurveLogArg (simpleOptimumRadius u)
noncomputable def simpleOptimumZlog (u : ℝ) : ℝ :=
  let a := simpleAffineOptimum u
  simpleCurveLog u a.1 a.2.2.1 a.2.2.2 (simpleOptimumRadius u)

theorem simpleOptimumY_pos {u : ℝ} (hu : SimpleParameter u) :
    0 < simpleOptimumY u := by
  obtain ⟨_,_,_,hr,hr1,_⟩ := simpleOptimumRaw_phi_and_stationarity hu
  unfold simpleOptimumY simpleCurveLogArg
  exact div_pos (by linarith) (sub_pos.mpr hr1)

theorem simpleOptimumY_analyticAt {u : ℝ} (hu : SimpleParameter u) :
    AnalyticAt ℝ simpleOptimumY u := by
  have hr := simpleOptimumRadius_analyticAt hu
  have hr1 := (simpleOptimumRaw_phi_and_stationarity hu).2.2.2.2.1
  exact (analyticAt_const.add hr).div (analyticAt_const.sub hr) (sub_pos.mpr hr1).ne'

theorem simpleOptimumZlog_eq_log {u : ℝ} (hu : SimpleParameter u) :
    simpleOptimumZlog u = Real.log (simpleOptimumY u) := by
  obtain ⟨x,η,s,r,hx,hrs,hRaw,hRad,hr,hr1,hsq,hs,hδ,hm,hc⟩ := simpleOptimumRaw_concrete hu
  let R := x*Real.cosh η
  have hR : 1+R ≠ 0 := by have h := mul_pos hx (Real.cosh_pos η); linarith
  have hv : (1/2)*s-u*x ≠ 0 := (simple_stationary_denominators hu hx hr hr1 hsq hδ hm hc).2
  unfold simpleOptimumZlog simpleOptimumY
  rw [simpleAffineOptimum,hRaw,hRad]
  change simpleCurveLog u (R/(1+R)) (x/(1+R)) (s/(1+R)) r = _
  rw [simpleCurveLog_exact_scaled_radius hR hx.ne' hv]
  unfold simpleCurveLogArg
  rw [Real.log_div (by linarith : 1+r ≠ 0) (by linarith : 1-r ≠ 0)]
  change ((1/2)*s-u*x)*((Real.log (1+r)-Real.log (1-r))/(2*r)) =
    s*(R-1/4)/(x*(1+R)) at hc
  calc
    _ = (2*r*s*(R-1/4)/(x*(1+R)))/((1/2)*s-u*x) := by rw [div_div]
    _ = (s*(R-1/4)/(x*(1+R)))*(2*r)/((1/2)*s-u*x) := by congr 1 <;> ring
    _ = _ := by
      have hv' : s-2*u*x ≠ 0 := by intro h; exact hv (by linear_combination h/2)
      rw [← hc]
      field_simp [hv,hv',hr.ne']

theorem simpleOptimumZlog_analyticAt {u : ℝ} (hu : SimpleParameter u) :
    AnalyticAt ℝ simpleOptimumZlog u := by
  apply (AnalyticAt.comp (f:=simpleOptimumY) (analyticAt_log (simpleOptimumY_pos hu))
    (simpleOptimumY_analyticAt hu)).congr
  have hopen : IsOpen {v | SimpleParameter v} := isOpen_Ioo
  filter_upwards [hopen.mem_nhds hu] with v hv
  exact (simpleOptimumZlog_eq_log hv).symm

noncomputable def simpleMeromorphicY {u : ℝ} (hu : SimpleParameter u) : RealMeromorphicGerm u :=
  meromorphicGerm simpleOptimumY (simpleOptimumY_analyticAt hu).meromorphicAt

noncomputable def simpleMeromorphicZ {u : ℝ} (hu : SimpleParameter u) : RealMeromorphicGerm u :=
  meromorphicGerm simpleOptimumZlog (simpleOptimumZlog_analyticAt hu).meromorphicAt

theorem simpleOptimumZlog_hasDerivAt {u : ℝ} (hu : SimpleParameter u) :
    HasDerivAt simpleOptimumZlog (deriv simpleOptimumY u/simpleOptimumY u) u := by
  have hd := (simpleOptimumY_analyticAt hu).differentiableAt.hasDerivAt.log (simpleOptimumY_pos hu).ne'
  apply hd.congr_of_eventuallyEq
  have hopen : IsOpen {v | SimpleParameter v} := isOpen_Ioo
  filter_upwards [hopen.mem_nhds hu] with v hv
  exact simpleOptimumZlog_eq_log hv

theorem simpleMeromorphic_log_deriv_mul {u : ℝ} (hu : SimpleParameter u) :
    Differential.deriv (simpleMeromorphicZ hu) * simpleMeromorphicY hu =
      Differential.deriv (simpleMeromorphicY hu) := by
  apply Subtype.ext
  change ((deriv simpleOptimumZlog * simpleOptimumY : ℝ → ℝ) :
    Germ (𝓝[≠] u) ℝ) = (deriv simpleOptimumY : ℝ → ℝ)
  apply Germ.coe_eq.mpr
  have hopen : IsOpen {v | SimpleParameter v} := isOpen_Ioo
  have h : ∀ᶠ v in 𝓝[≠] u, SimpleParameter v :=
    eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hu)
  filter_upwards [h] with v hv
  change deriv simpleOptimumZlog v * simpleOptimumY v = deriv simpleOptimumY v
  rw [(simpleOptimumZlog_hasDerivAt hv).deriv,div_mul_cancel₀ _ (simpleOptimumY_pos hv).ne']

end Vienna08
