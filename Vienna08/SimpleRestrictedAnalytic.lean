module
public import Vienna08.SimpleBoundaryHessian
public import Vienna08.AnalyticStationarySelection

@[expose] public section
open Set Filter
open scoped Topology
namespace Vienna08
set_option maxHeartbeats 1500000

abbrev SimpleRestrictedSpace := ℝ × (ℝ × ℝ)

noncomputable def simpleRestrictedGradient (v : SimpleRestrictedSpace) : ℝ × ℝ :=
  let D := fderiv ℝ simpleRestrictedObjective v
  (D (0,(1,0)),D (0,(0,1)))

theorem simpleRestrictedGradient_analyticAt {u : ℝ} (hu : SimpleParameter u) :
    AnalyticAt ℝ simpleRestrictedGradient (u,simpleRestrictedOptimum u) := by
  let z := (u,simpleRestrictedOptimum u)
  have hD : AnalyticAt ℝ (fderiv ℝ simpleRestrictedObjective) z :=
    (simpleRestrictedObjective_analyticAt_optimum hu).fderiv
  let e₁ : (SimpleRestrictedSpace →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0,(1,0))
  let e₂ : (SimpleRestrictedSpace →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0,(0,1))
  change AnalyticAt ℝ
    (fun w => (e₁ (fderiv ℝ simpleRestrictedObjective w),e₂ (fderiv ℝ simpleRestrictedObjective w))) z
  exact ((e₁.analyticAt _).comp hD).prod ((e₂.analyticAt _).comp hD)

theorem simpleRestrictedOptimum_continuousAt {u : ℝ} (hu : SimpleParameter u) :
    ContinuousAt simpleRestrictedOptimum u := by
  let p := simpleOptimumRaw u
  have hD : 1+p.1 ≠ 0 := (simpleOptimumRaw_phi_and_stationarity hu).2.2.1
  have hT : ContinuousAt simpleProjectiveToAffine p := by
    have hc : ContinuousAt (fun q : SimpleAffineCoord => 1+q.1) p := by fun_prop
    apply ContinuousAt.prodMk
    · exact continuous_fst.continuousAt.div hc hD
    apply ContinuousAt.prodMk
    · exact (by fun_prop : ContinuousAt (fun q : SimpleAffineCoord => q.2.1) p).div hc hD
    apply ContinuousAt.prodMk
    · exact (by fun_prop : ContinuousAt (fun q : SimpleAffineCoord => q.2.2.1) p).div hc hD
    · exact (by fun_prop : ContinuousAt (fun q : SimpleAffineCoord => q.2.2.2) p).div hc hD
  have ha : ContinuousAt simpleAffineOptimum u :=
    ContinuousAt.comp (f:=simpleOptimumRaw) (x:=u) hT (simpleOptimumRaw_continuousAt hu)
  exact ha.snd.snd

theorem simpleRestrictedOptimum_stationary {u : ℝ} (hu : SimpleParameter u) :
    simpleRestrictedGradient (u,simpleRestrictedOptimum u) = 0 := by
  let z := simpleRestrictedOptimum u
  have hA := simpleRestrictedObjective_analyticAt_optimum hu
  have hm := simpleRestrictedOptimum_localMin hu
  have ht (v : ℝ × ℝ) : fderiv ℝ simpleRestrictedObjective (u,z) (0,v) = 0 := by
    let l : ℝ → SimpleRestrictedSpace := fun t => (u,z+t • v)
    have hl₀ : l 0 = (u,z) := by simp [l]
    have hD : HasDerivAt l (0,v) 0 := by
      simpa [l] using (hasDerivAt_const (0:ℝ) u).prodMk
        (((hasDerivAt_id (0:ℝ)).smul_const v).const_add z)
    have hh : IsLocalMin (simpleRestrictedObjective ∘ l) 0 := by
      have hh₀ : Tendsto (fun t : ℝ => z+t • v) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun t : ℝ => z+t • v) 0 := by fun_prop
        simpa using hc.tendsto
      change ∀ᶠ t in 𝓝 (0 : ℝ), simpleRestrictedObjective (l 0) ≤ simpleRestrictedObjective (l t)
      rw [hl₀]
      exact hh₀ (show ∀ᶠ t in 𝓝 z, simpleRestrictedObjective (u,z) ≤ simpleRestrictedObjective (u,t) from hm)
    have hF : HasFDerivAt simpleRestrictedObjective
        (fderiv ℝ simpleRestrictedObjective (u,z)) (l 0) :=
      hl₀.symm ▸ hA.differentiableAt.hasFDerivAt
    exact hh.hasDerivAt_eq_zero (hF.comp_hasDerivAt 0 hD)
  apply Prod.ext
  · exact ht (1,0)
  · exact ht (0,1)

theorem simpleRestrictedGradient_derivative_pos {u : ℝ} (hu : SimpleParameter u)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < pairDotCLM v
      (fderiv ℝ simpleRestrictedGradient (u,simpleRestrictedOptimum u) (0,v)) := by
  let z := simpleRestrictedOptimum u
  let w := (u,z)
  let ψ := fun t : ℝ => (u,z+t • v)
  let F := simpleRestrictedObjective
  let G := F ∘ ψ
  have hψ₀ : ψ 0 = w := by simp [ψ,w]
  have hψD (t : ℝ) : HasDerivAt ψ (0,v) t := by
    simpa [ψ] using (hasDerivAt_const t u).prodMk (((hasDerivAt_id t).smul_const v).const_add z)
  have hψ : Tendsto ψ (𝓝 0) (𝓝 w) := hψ₀ ▸ (hψD 0).continuousAt.tendsto
  have hf : AnalyticAt ℝ F w := simpleRestrictedObjective_analyticAt_optimum hu
  have hg : AnalyticAt ℝ simpleRestrictedGradient w := simpleRestrictedGradient_analyticAt hu
  have he : deriv G =ᶠ[𝓝 (0 : ℝ)] fun t => pairDotCLM v (simpleRestrictedGradient (ψ t)) := by
    filter_upwards [hψ hf.eventually_analyticAt] with t ht
    have ht' : AnalyticAt ℝ F (ψ t) := ht
    have hd := (ht'.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hψD t)).deriv
    change deriv G t = fderiv ℝ F (ψ t) (0,v) at hd
    rw [hd,clm_pair_basis]
    rfl
  have hder : HasDerivAt (deriv G)
      (pairDotCLM v (fderiv ℝ simpleRestrictedGradient w (0,v))) 0 := by
    have hh : HasDerivAt (fun t => pairDotCLM v (simpleRestrictedGradient (ψ t)))
        (pairDotCLM v (fderiv ℝ simpleRestrictedGradient w (0,v))) 0 := by
      have hgg : HasFDerivAt simpleRestrictedGradient (fderiv ℝ simpleRestrictedGradient w) (ψ 0) :=
        hψ₀.symm ▸ hg.differentiableAt.hasFDerivAt
      exact (pairDotCLM v).hasFDerivAt.comp_hasDerivAt 0 (hgg.comp_hasDerivAt 0 (hψD 0))
    exact hh.congr_of_eventuallyEq he
  let f := fun p => simpleRestrictedObjective (u,p)
  have hf' : AnalyticAt ℝ f z := hf.comp (analyticAt_const.prod analyticAt_id)
  have hh := analytic_line_has_second (v:=v) hf'
  change HasDerivAt (deriv G) _ 0 at hh
  rw [hder.unique hh]
  exact simpleRestrictedObjective_curvature_pos hu hv

theorem simpleRestricted_joint_strictDeriv {u : ℝ} (hu : SimpleParameter u) :
    ∃ i : SimpleRestrictedSpace ≃L[ℝ] SimpleRestrictedSpace,
      HasStrictFDerivAt (fun y : SimpleRestrictedSpace => (y.1,simpleRestrictedGradient y))
        i.toContinuousLinearMap (u,simpleRestrictedOptimum u) := by
  let w := (u,simpleRestrictedOptimum u)
  let L := fderiv ℝ simpleRestrictedGradient w
  let H := L.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  have hH : Function.Injective H := by
    intro a b hab
    by_contra hn
    have hv : a-b ≠ 0 := sub_ne_zero.mpr hn
    have h0 : H (a-b) = 0 := by rw [map_sub,hab,sub_self]
    change L (0,a-b) = 0 at h0
    have hpos := simpleRestrictedGradient_derivative_pos hu hv
    change 0 < pairDotCLM (a-b) (L (0,a-b)) at hpos
    rw [h0,map_zero] at hpos
    exact (lt_irrefl 0 hpos)
  let e := (LinearEquiv.ofInjectiveEndo H.toLinearMap hH).toContinuousLinearEquiv
  let i := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd e
    (L.comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)))
  refine ⟨i,?_⟩
  have hg : AnalyticAt ℝ simpleRestrictedGradient w := simpleRestrictedGradient_analyticAt hu
  convert (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasStrictFDerivAt.prodMk hg.hasStrictFDerivAt using 1
  · rfl
  · apply ContinuousLinearMap.ext
    rintro ⟨t,y⟩
    change i (t,y) = (t,L (t,y))
    rw [ContinuousLinearEquiv.skewProd_apply]
    apply Prod.ext
    · rfl
    · have he : e y = H y := by simp [e]
      change e y+L (t,0)=L (t,y)
      rw [he]
      change L (0,y)+L (t,0)=L (t,y)
      rw [← map_add]
      simp

theorem simpleRestrictedOptimum_analyticAt {u : ℝ} (hu : SimpleParameter u) :
    AnalyticAt ℝ simpleRestrictedOptimum u := by
  obtain ⟨i,hi⟩ := simpleRestricted_joint_strictDeriv hu
  have hA := simpleRestrictedGradient_analyticAt hu
  have hoffen : IsOpen {t | SimpleParameter t} := isOpen_Ioo
  have hn : ∀ᶠ t in 𝓝 u, SimpleParameter t := hoffen.mem_nhds hu
  exact analyticStationarySelection simpleRestrictedGradient simpleRestrictedOptimum u i
    (analyticAt_fst.prod hA) hi (simpleRestrictedOptimum_continuousAt hu)
    (simpleRestrictedOptimum_stationary hu)
    (hn.mono (fun _ ht => simpleRestrictedOptimum_stationary ht))

end Vienna08
