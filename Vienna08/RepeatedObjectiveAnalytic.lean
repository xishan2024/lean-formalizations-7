module
public import Vienna08.RepeatedAffineChart
public import Vienna08.AnalyticStationarySelection
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
open Filter Set
open scoped Topology
namespace Vienna08
set_option maxHeartbeats 900000

theorem realSqrt_analyticAt_of_pos {a : ℝ} (ha : 0 < a) : AnalyticAt ℝ Real.sqrt a := by
  let F := fun t : ℝ => Real.log t * (1/2 : ℝ)
  have haF : AnalyticAt ℝ F a := (analyticAt_log ha).mul analyticAt_const
  have he : AnalyticAt ℝ Real.exp (F a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_analytic (F a)
  apply (AnalyticAt.comp (f := F) (x := a) he haF).congr
  filter_upwards [eventually_gt_nhds ha] with t ht
  change Real.exp (Real.log t * (1/2)) = Real.sqrt t
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ht]

theorem repeatedLogH_analyticAt {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    AnalyticAt ℝ repeatedLogH r := by
  have hp : AnalyticAt ℝ (fun t : ℝ => 1+t) r := analyticAt_const.add analyticAt_id
  have hm : AnalyticAt ℝ (fun t : ℝ => 1-t) r := analyticAt_const.sub analyticAt_id
  have hLp : AnalyticAt ℝ (fun t : ℝ => Real.log (1+t)) r :=
    AnalyticAt.comp (f := fun t : ℝ => 1+t) (analyticAt_log (by linarith)) hp
  have hLm : AnalyticAt ℝ (fun t : ℝ => Real.log (1-t)) r :=
    AnalyticAt.comp (f := fun t : ℝ => 1-t) (analyticAt_log (by linarith)) hm
  exact (hLp.sub hLm).div (analyticAt_const.mul analyticAt_id) (mul_ne_zero (by norm_num) hr.ne')

theorem repeatedTraceLog_analyticAt (u x s : ℝ) (hx : 0 < x) (hxs : x^2+s^2 < 1) :
    AnalyticAt ℝ
      (fun z : ℝ × (ℝ × ℝ) => traceLog (repeatedSpectrumFamily z.1) (rho z.2.1 0 z.2.1 z.2.2))
      (u,(x,s)) := by
  let w := (u,(x,s))
  let U : ℝ × (ℝ × ℝ) → ℝ := Prod.fst
  let X : ℝ × (ℝ × ℝ) → ℝ := fun z => z.2.1
  let S : ℝ × (ℝ × ℝ) → ℝ := fun z => z.2.2
  let r := fun z => repeatedRadius (X z) (S z)
  have hU : AnalyticAt ℝ U w := analyticAt_fst
  have hX : AnalyticAt ℝ X w :=
    AnalyticAt.comp (f := Prod.snd) (x := w) analyticAt_fst analyticAt_snd
  have hS : AnalyticAt ℝ S w :=
    AnalyticAt.comp (f := Prod.snd) (x := w) analyticAt_snd analyticAt_snd
  have hRd : AnalyticAt ℝ (fun y => (S y)^2+(X y)^2) w := (hS.pow 2).add (hX.pow 2)
  have hR : AnalyticAt ℝ r w := AnalyticAt.comp (f := fun y => (S y)^2+(X y)^2) (x := w)
    (realSqrt_analyticAt_of_pos (by change 0 < s^2+x^2; positivity)) hRd
  have hr : 0 < r w := repeatedRadius_pos hx
  have hr1 : r w < 1 := repeatedRadius_lt_one hx hxs
  have hhr : AnalyticAt ℝ (fun y => repeatedLogH (r y)) w :=
    AnalyticAt.comp (f := r) (x := w) (repeatedLogH_analyticAt hr hr1) hR
  have hlogR : AnalyticAt ℝ (fun y => Real.log (1-(r y)^2)) w :=
    AnalyticAt.comp (f := fun y => 1-(r y)^2) (x := w)
      (analyticAt_log (by change 0 < 1-(r w)^2; nlinarith)) (analyticAt_const.sub (hR.pow 2))
  have hlogX : AnalyticAt ℝ (fun y => Real.log (X y)) w :=
    AnalyticAt.comp (f := X) (x := w) (analyticAt_log hx) hX
  have hlog1X : AnalyticAt ℝ (fun y => Real.log (1+X y)) w :=
    AnalyticAt.comp (f := fun y => 1+X y) (x := w) (analyticAt_log (by change 0 < 1+x; linarith))
      (analyticAt_const.add hX)
  have hL : AnalyticAt ℝ (fun y => repeatedScalarL (1/4) (1/2) (U y) (X y) (S y) (r y)) w :=
    ((((analyticAt_const.mul hlogR).add
        (((analyticAt_const.mul hX).add (hU.mul hS)).mul hhr)).add
          (analyticAt_const.mul hlogX)).sub (analyticAt_const.mul hlog1X))
  have hscaled : AnalyticAt ℝ (fun y => -Real.log 2+
      repeatedScalarL (1/4) (1/2) (U y) (X y) (S y) (r y)/(1+1/4)) w :=
    analyticAt_const.add (hL.div_const)
  apply hscaled.congr
  have ht : ContinuousAt Prod.snd w := continuous_snd.continuousAt
  have hmem : (x,s) ∈ repeatedOptimizerParameterDomain := ⟨hx,hxs⟩
  filter_upwards [ht.tendsto (repeatedOptimizerParameterDomain_open.mem_nhds hmem)] with y hy
  have hy' : 0 < X y ∧ (X y)^2+(S y)^2 < 1 := hy
  exact (repeated_traceLog_explicit (p := 1/4) (v := 1/2) (u := U y)
    (by norm_num) hy'.1 (repeatedRadius_pos hy'.1) (repeatedRadius_lt_one hy'.1 hy'.2)
    (repeatedRadius_sq (X y) (S y)).symm).symm

end Vienna08
