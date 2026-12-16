module
public import Vienna08.RepeatedAffineHessian
@[expose] public section
open Filter Set
open scoped Topology
namespace Vienna08
set_option maxHeartbeats 1250000

abbrev RepeatParameterSpace := ℝ × (ℝ × ℝ)

noncomputable def repeatedAffineOptimum (u : ℝ) : ℝ × ℝ :=
  repeatedProjectiveToAffine (repeatedOptimumZ u)

theorem repeatedAffineOptimum_continuousAt {u : ℝ} (hu : RepeatedParameter u) :
    ContinuousAt repeatedAffineOptimum u := by
  have hr : 0 < (repeatedOptimumZ u).1 := (repeatedOptimumZ_spec hu).1.1
  let w := repeatedOptimumZ u
  have hd : ContinuousAt (fun z : ℝ × ℝ => 1+z.1) w :=
    continuousAt_const.add continuous_fst.continuousAt
  have hn : 1+w.1 ≠ 0 := by dsimp [w]; linarith
  have hf : ContinuousAt repeatedProjectiveToAffine w :=
    (continuous_fst.continuousAt.div hd hn).prodMk
      (continuous_snd.continuousAt.div hd hn)
  exact ContinuousAt.comp (f := repeatedOptimumZ) (x := u) hf (repeatedOptimumZ_continuousAt hu)

theorem repeatedAffineOptimum_isLocalMin {u : ℝ} (hu : RepeatedParameter u) :
    IsLocalMin (fun y => repeatedAffineObjective (u,y)) (repeatedAffineOptimum u) := by
  let a := repeatedAffineOptimum u
  let p := repeatedOptimumZ u
  let f := fun z : ℝ × ℝ => traceLog (repeatedSpectrumFamily u) (rho z.1 0 z.1 z.2)
  obtain ⟨hp,hmax⟩ := repeatedOptimumZ_globalMax hu
  have hx : 0 < p.1 := hp.1
  have ha : a.1 < 1 := (div_lt_one (by linarith : 0 < 1+p.1)).mpr (by linarith)
  have hk : repeatedAffineToProjective a = p := repeatedProjectiveAffine_inverse hx
  have hcont : ContinuousAt repeatedAffineToProjective a := by
    have hD : ContinuousAt (fun z : ℝ × ℝ => 1-z.1) a :=
      continuousAt_const.sub continuous_fst.continuousAt
    exact (continuous_fst.continuousAt.div hD (sub_pos.mpr ha).ne').prodMk
      (continuous_snd.continuousAt.div hD (sub_pos.mpr ha).ne')
  have hlim : Tendsto repeatedAffineToProjective (𝓝 a) (𝓝 p) :=
    hk ▸ hcont.tendsto
  have hopen := repeatedOptimizerParameterDomain_open.mem_nhds hp
  have hnear : ∀ᶠ y : ℝ × ℝ in 𝓝 a, y.1 < 1 :=
    continuous_fst.continuousAt.tendsto.eventually (eventually_lt_nhds ha)
  show ∀ᶠ y in 𝓝 a, repeatedAffineObjective (u,a) ≤ repeatedAffineObjective (u,y)
  filter_upwards [hnear,hlim hopen] with y hy hpy
  have hxy : 0 < (repeatedAffineToProjective y).1 := hpy.1
  have hA := repeatedAffineDensity_ofProjective (s := p.2) hx
  have hY := repeatedAffineDensity_ofProjective (s := (repeatedAffineToProjective y).2) hxy
  rw [repeatedAffineProjective_inverse hy] at hY
  change -traceLog (repeatedSpectrumFamily u) (repeatedAffineDensity a) ≤
    -traceLog (repeatedSpectrumFamily u) (repeatedAffineDensity y)
  rw [show a = repeatedProjectiveToAffine (p.1,p.2) from rfl,hA,hY]
  exact neg_le_neg (hmax hpy)

theorem repeatedAffineOptimum_stationary {u : ℝ} (hu : RepeatedParameter u) :
    repeatedAffineGradient (u,repeatedAffineOptimum u) = 0 := by
  let z := repeatedAffineOptimum u
  let p := repeatedOptimumZ u
  have hp : p ∈ repeatedOptimizerParameterDomain := (repeatedOptimumZ_spec hu).1
  have hA : AnalyticAt ℝ repeatedAffineObjective (u,z) :=
    repeatedAffineObjective_analyticAt hp.1 hp.2
  have hm := repeatedAffineOptimum_isLocalMin hu
  have ht (v : ℝ × ℝ) : fderiv ℝ repeatedAffineObjective (u,z) (0,v) = 0 := by
    let l : ℝ → RepeatParameterSpace := fun t => (u,z+t • v)
    have hl₀ : l 0 = (u,z) := by simp [l]
    have hD : HasDerivAt l (0,v) 0 := by
      have hh := (((hasDerivAt_id (0:ℝ)).smul_const ((0 : ℝ),v)).const_add (u,z))
      have he : (fun y : ℝ => (u,z)+y • ((0 : ℝ),v)) = l := by
        funext t
        apply Prod.ext
        · change u+t*0=u
          ring
        · rfl
      simpa only [id_eq,one_smul,he] using hh
    have hh : IsLocalMin (repeatedAffineObjective ∘ l) 0 := by
      have hh₀ : Tendsto (fun t : ℝ => z+t • v) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun t : ℝ => z+t • v) 0 := by fun_prop
        simpa using hc.tendsto
      change ∀ᶠ t in 𝓝 (0 : ℝ), repeatedAffineObjective (l 0) ≤ repeatedAffineObjective (l t)
      rw [hl₀]
      exact hh₀ (show ∀ᶠ t in 𝓝 z, repeatedAffineObjective (u,z) ≤ repeatedAffineObjective (u,t) from hm)
    have hF : HasFDerivAt repeatedAffineObjective
        (fderiv ℝ repeatedAffineObjective (u,z)) (l 0) :=
      hl₀.symm ▸ hA.differentiableAt.hasFDerivAt
    exact hh.hasDerivAt_eq_zero (hF.comp_hasDerivAt 0 hD)
  apply Prod.ext
  · exact ht (1,0)
  · exact ht (0,1)

theorem repeatedAffine_joint_strictDeriv {u x s : ℝ} (hu : RepeatedParameter u)
    (hx : 0 < x) (hxs : x^2+s^2 < 1) :
    ∃ i : RepeatParameterSpace ≃L[ℝ] RepeatParameterSpace,
      HasStrictFDerivAt (fun y : RepeatParameterSpace => (y.1,repeatedAffineGradient y))
        i.toContinuousLinearMap (u,repeatedProjectiveToAffine (x,s)) := by
  let w := (u,repeatedProjectiveToAffine (x,s))
  let L := fderiv ℝ repeatedAffineGradient w
  let H := L.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  have hH : Function.Injective H := by
    intro a b hab
    by_contra hn
    have hv : a-b ≠ 0 := sub_ne_zero.mpr hn
    have h0 : H (a-b) = 0 := by rw [map_sub,hab,sub_self]
    change L (0,a-b) = 0 at h0
    have hpos := repeatedAffineGradient_derivative_pos hu hx hxs hv
    change 0 < pairDotCLM (a-b) (L (0,a-b)) at hpos
    rw [h0,map_zero] at hpos
    exact (lt_irrefl 0 hpos)
  let e := (LinearEquiv.ofInjectiveEndo H.toLinearMap hH).toContinuousLinearEquiv
  let i := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd e
    (L.comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)))
  refine ⟨i,?_⟩
  have hg : AnalyticAt ℝ repeatedAffineGradient w := repeatedAffineGradient_analyticAt hx hxs
  convert (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasStrictFDerivAt.prodMk
    hg.hasStrictFDerivAt using 1
  · rfl
  · apply ContinuousLinearMap.ext
    rintro ⟨t,y⟩
    change (i (t,y)) = (t,L (t,y))
    rw [ContinuousLinearEquiv.skewProd_apply]
    apply Prod.ext
    · rfl
    · have he : e y = H y := by simp [e]
      change e y+L (t,0)=L (t,y)
      rw [he]
      change L (0,y)+L (t,0)=L (t,y)
      rw [← map_add]
      simp

theorem repeatedAffineOptimum_analyticAt {u : ℝ} (hu : RepeatedParameter u) :
    AnalyticAt ℝ repeatedAffineOptimum u := by
  let p := repeatedOptimumZ u
  have hp : p ∈ repeatedOptimizerParameterDomain := (repeatedOptimumZ_spec hu).1
  obtain ⟨i,hi⟩ := repeatedAffine_joint_strictDeriv hu hp.1 hp.2
  have hA : AnalyticAt ℝ repeatedAffineGradient (u,repeatedAffineOptimum u) :=
    repeatedAffineGradient_analyticAt hp.1 hp.2
  have hopen : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  have hn : ∀ᶠ t in 𝓝 u, RepeatedParameter t := hopen.mem_nhds hu
  exact analyticStationarySelection repeatedAffineGradient repeatedAffineOptimum u i
    (analyticAt_fst.prod hA) hi (repeatedAffineOptimum_continuousAt hu)
    (repeatedAffineOptimum_stationary hu)
    (hn.mono (fun _ ht => repeatedAffineOptimum_stationary ht))

theorem repeatedOptimumZ_analyticAt {u : ℝ} (hu : RepeatedParameter u) :
    AnalyticAt ℝ repeatedOptimumZ u := by
  let a := repeatedAffineOptimum u
  have hpa : (repeatedOptimumZ u).1 > 0 := (repeatedOptimumZ_spec hu).1.1
  have ha : a.1 < 1 := (div_lt_one (by linarith : 0 < 1+(repeatedOptimumZ u).1)).mpr (by linarith)
  have hD : AnalyticAt ℝ (fun y : ℝ × ℝ => 1-y.1) a := analyticAt_const.sub analyticAt_fst
  have hn := (sub_pos.mpr ha).ne'
  have hk : AnalyticAt ℝ repeatedAffineToProjective a :=
    (analyticAt_fst.div hD hn).prod (analyticAt_snd.div hD hn)
  apply (AnalyticAt.comp (f := repeatedAffineOptimum) (x := u) hk
    (repeatedAffineOptimum_analyticAt hu)).congr
  have hopen : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  filter_upwards [hopen.mem_nhds hu] with t ht
  exact repeatedProjectiveAffine_inverse (repeatedOptimumZ_spec ht).1.1

end Vienna08
