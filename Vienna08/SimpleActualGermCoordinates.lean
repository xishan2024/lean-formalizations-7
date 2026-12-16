module
public import Vienna08.SimpleGermRegular
public import Vienna08.RepeatedOptimizerNonalgebraic

@[expose] public section

open Filter Differential
open scoped Topology Differential

namespace Vienna08
set_option maxHeartbeats 1700000

theorem simpleOptimum_curve_affine {u : ℝ} (hu : SimpleParameter u) :
    let a := simpleAffineOptimum u
    let r := simpleOptimumRadius u
    simpleSpectrumCurve (1/4) (1/8) (1/2) u a.1 a.2.2.1 a.2.2.2 r := by
  obtain ⟨hq,hmin⟩ := simpleOptimizer_spec hu
  obtain ⟨x,η,s,r,hz,heq,hr,hr1,hsq,hδ,hm,hc,hcurve⟩ := simple_optimum_actual_curve hu hq hmin
  have hR : 1+x*Real.cosh η ≠ 0 := by have h := mul_pos hz.1 (Real.cosh_pos η); linarith
  have hRaw : simpleOptimumRaw u = (x*Real.cosh η,x*Real.sinh η,x,s) := by
    unfold simpleOptimumRaw
    rw [heq]
    exact simpleRawChart_rho hR
  have hRad : simpleOptimumRadius u = r := by
    unfold simpleOptimumRadius
    rw [hRaw]
    have h := repeatedRadius_sq x s
    have hp := repeatedRadius_pos (s:=s) hz.1
    nlinarith
  simpa only [simpleAffineOptimum,hRaw,hRad,simpleProjectiveToAffine] using hcurve

noncomputable def simpleGerm_z {u : ℝ} (hu : SimpleParameter u) : RealMeromorphicGerm u :=
  meromorphicGerm (fun t => (simpleAffineOptimum t).1)
    (analyticAt_fst.comp (simpleAffineOptimum_analyticAt hu)).meromorphicAt

noncomputable def simpleGerm_w {u : ℝ} (hu : SimpleParameter u) : RealMeromorphicGerm u :=
  meromorphicGerm (fun t => (simpleAffineOptimum t).2.2.1)
    (((analyticAt_fst.comp analyticAt_snd).comp analyticAt_snd).comp
      (simpleAffineOptimum_analyticAt hu)).meromorphicAt

noncomputable def simpleGerm_b {u : ℝ} (hu : SimpleParameter u) : RealMeromorphicGerm u :=
  meromorphicGerm (fun t => (simpleAffineOptimum t).2.2.2)
    (((analyticAt_snd.comp analyticAt_snd).comp analyticAt_snd).comp
      (simpleAffineOptimum_analyticAt hu)).meromorphicAt

noncomputable def simpleGerm_r {u : ℝ} (hu : SimpleParameter u) : RealMeromorphicGerm u :=
  meromorphicGerm simpleOptimumRadius (simpleOptimumRadius_analyticAt hu).meromorphicAt

theorem simpleParameter_eventually {u : ℝ} (hu : SimpleParameter u) :
    ∀ᶠ a in 𝓝[≠] u, SimpleParameter a :=
  eventually_nhdsWithin_of_eventually_nhds ((isOpen_Ioo : IsOpen {v | SimpleParameter v}).mem_nhds hu)

theorem simpleGerm_const_frac (u : ℝ) (n d : ℕ) :
    meromorphicGerm (fun _ : ℝ => (n:ℝ)/d) (MeromorphicAt.const _ u) =
      (n : RealMeromorphicGerm u)/d := by
  change algebraMap ℝ (RealMeromorphicGerm u) ((n:ℝ)/d)=(n:RealMeromorphicGerm u)/d
  simp only [map_div₀,map_natCast]

theorem simpleGerm_c1_10 (u : ℝ) :
    meromorphicGerm (fun _ : ℝ => (1/10:ℝ)) (MeromorphicAt.const _ u) =
      (1/10:RealMeromorphicGerm u) := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using simpleGerm_const_frac u 1 10

theorem simpleGerm_c5_4 (u : ℝ) :
    meromorphicGerm (fun _ : ℝ => (5/4:ℝ)) (MeromorphicAt.const _ u) =
      (5/4:RealMeromorphicGerm u) := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using simpleGerm_const_frac u 5 4

theorem simpleGerm_c3_2 (u : ℝ) :
    meromorphicGerm (fun _ : ℝ => (3/2:ℝ)) (MeromorphicAt.const _ u) =
      (3/2:RealMeromorphicGerm u) := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using simpleGerm_const_frac u 3 2

theorem simpleGerm_c1_2 (u : ℝ) :
    meromorphicGerm (fun _ : ℝ => (1/2:ℝ)) (MeromorphicAt.const _ u) =
      (1/2:RealMeromorphicGerm u) := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using simpleGerm_const_frac u 1 2

theorem simpleGerm_c1_4 (u : ℝ) :
    meromorphicGerm (fun _ : ℝ => (1/4:ℝ)) (MeromorphicAt.const _ u) =
      (1/4:RealMeromorphicGerm u) := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using simpleGerm_const_frac u 1 4

theorem simpleGerm_curve_polys {u : ℝ} (hu : SimpleParameter u) :
    let z := simpleGerm_z hu
    let w := simpleGerm_w hu
    let b := simpleGerm_b hu
    let r := simpleGerm_r hu
    z^2-w^2=(1/10)^2 ∧
      (5/4)*b^2-(realParameterGerm u)*b+(3/2)*z-(1/2)*w-1/4-(5/4)*(1/10)^2=0 ∧
      r^2*(1-z)^2=w^2+b^2 := by
  constructor
  · rw [← simpleGerm_c1_10 u]
    apply Subtype.ext
    change ((fun a => (simpleAffineOptimum a).1^2-(simpleAffineOptimum a).2.2.1^2) :
      Germ (𝓝[≠] u) ℝ) = ((fun _ : ℝ => (1/10:ℝ)^2) : Germ (𝓝[≠] u) ℝ)
    apply Germ.coe_eq.mpr
    filter_upwards [simpleParameter_eventually hu] with a ha
    change (simpleAffineOptimum a).1^2-(simpleAffineOptimum a).2.2.1^2=(1/10:ℝ)^2
    simpa only [simpleSpectrumCurve,show (1/8:ℝ)/(1+1/4)=1/10 by norm_num] using
      (simpleOptimum_curve_affine ha).1
  constructor
  · rw [← simpleGerm_c5_4 u,← simpleGerm_c3_2 u,
      ← simpleGerm_c1_2 u,← simpleGerm_c1_4 u,← simpleGerm_c1_10 u]
    apply Subtype.ext
    change ((fun a => let p := simpleAffineOptimum a
      (5/4)*p.2.2.2^2-a*p.2.2.2+(3/2)*p.1-(1/2)*p.2.2.1-1/4-(5/4)*(1/10)^2) :
        Germ (𝓝[≠] u) ℝ) = ((0 : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ)
    apply Germ.coe_eq.mpr
    filter_upwards [simpleParameter_eventually hu] with a ha
    let p := simpleAffineOptimum a
    change (5/4)*p.2.2.2^2-a*p.2.2.2+(3/2)*p.1-(1/2)*p.2.2.1-1/4-(5/4)*(1/10)^2=0
    have h := (simpleOptimum_curve_affine ha).2.1
    norm_num at h
    linear_combination h
  · apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [simpleParameter_eventually hu] with a ha
    change (simpleOptimumRadius a)^2*(1-(simpleAffineOptimum a).1)^2 =
      (simpleAffineOptimum a).2.2.1^2+(simpleAffineOptimum a).2.2.2^2
    exact (simpleOptimum_curve_affine ha).2.2

theorem simpleGerm_curve_den_ne_zero {u : ℝ} (hu : SimpleParameter u) :
    1-simpleGerm_z hu ≠ 0 := by
  intro h
  have he := congrArg Subtype.val h
  have he' : ∀ᶠ a in 𝓝[≠] u, 1-(simpleAffineOptimum a).1=0 := Germ.coe_eq.mp he
  have hn := (simpleParameter_eventually hu).mono fun a ha => (sub_pos.mpr (simpleAffineOptimum_chart ha).1.1).ne'
  exact ((he'.and hn).mono fun a ha => ha.2 ha.1).exists.choose_spec

theorem simpleGerm_Y_formula {u : ℝ} (hu : SimpleParameter u) :
    simpleMeromorphicY hu = simpleCurveLogArg (simpleGerm_r hu) := by
  have hn := (simpleParameter_eventually hu).mono fun a ha =>
    (sub_pos.mpr (simpleOptimumRaw_phi_and_stationarity ha).2.2.2.2.1).ne'
  unfold simpleCurveLogArg
  have hr := (simpleOptimumRadius_analyticAt hu).meromorphicAt
  exact meromorphicGerm_div ((MeromorphicAt.const 1 u).add hr) ((MeromorphicAt.const 1 u).sub hr) hn

theorem simpleGerm_Z_formula {u : ℝ} (hu : SimpleParameter u) :
    simpleMeromorphicZ hu = simpleCurveLog (realParameterGerm u) (simpleGerm_z hu)
      (simpleGerm_w hu) (simpleGerm_b hu) (simpleGerm_r hu) := by
  let v : ℝ → ℝ := fun t => (simpleAffineOptimum t).1
  let W : ℝ → ℝ := fun t => (simpleAffineOptimum t).2.2.1
  let B : ℝ → ℝ := fun t => (simpleAffineOptimum t).2.2.2
  let A := simpleAffineOptimum_analyticAt hu
  have hv := (AnalyticAt.comp (f := simpleAffineOptimum) (x:=u) analyticAt_fst A).meromorphicAt
  have hW := (AnalyticAt.comp (f := simpleAffineOptimum) (x:=u)
    ((analyticAt_fst.comp analyticAt_snd).comp analyticAt_snd) A).meromorphicAt
  have hB := (AnalyticAt.comp (f := simpleAffineOptimum) (x:=u)
    ((analyticAt_snd.comp analyticAt_snd).comp analyticAt_snd) A).meromorphicAt
  have hR := (simpleOptimumRadius_analyticAt hu).meromorphicAt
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
  unfold simpleCurveLog
  rw [← simpleGerm_c5_4 u,← simpleGerm_c1_4 u,← simpleGerm_c1_2 u]
  exact meromorphicGerm_div
    (((((MeromorphicAt.const 2 u).mul hR).mul hB).mul ((MeromorphicAt.const 1 u).sub hv)).mul
      (((MeromorphicAt.const (5/4) u).mul hv).sub (MeromorphicAt.const (1/4) u)))
    (hW.mul (((MeromorphicAt.const (1/2) u).mul hB).sub (ht.mul hW))) hn

end Vienna08
