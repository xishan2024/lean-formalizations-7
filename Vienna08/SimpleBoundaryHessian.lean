module
public import Vienna08.SimpleAffineRestricted
public import Vienna08.SimpleAffineHessian

@[expose] public section

open Set Filter
open scoped Topology

namespace Vienna08
set_option maxHeartbeats 2200000

noncomputable def simpleBoundaryR (a : ℝ) : ℝ := Real.sqrt (a^2+(1/10)^2)

theorem simpleBoundaryR_pos (a : ℝ) : 0 < simpleBoundaryR a := by
  unfold simpleBoundaryR
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg a]

theorem simpleBoundaryR_sq (a : ℝ) : simpleBoundaryR a^2=a^2+(1/10)^2 :=
  Real.sq_sqrt (by positivity)

theorem simpleBoundaryR_deriv (a : ℝ) :
    HasDerivAt simpleBoundaryR (a/simpleBoundaryR a) a := by
  have hp : 0 < a^2+(1/10)^2 := by nlinarith [sq_nonneg a]
  have h := (Real.hasDerivAt_sqrt hp.ne').comp a
    (((hasDerivAt_id a).pow 2).add_const ((1/10 : ℝ)^2))
  convert h using 1
  · rfl
  · dsimp [simpleBoundaryR]; ring

theorem simpleBoundaryR_slope_deriv (a : ℝ) :
    HasDerivAt (fun t => t/simpleBoundaryR t) (((1/10)^2)/(simpleBoundaryR a)^3) a := by
  have hr := simpleBoundaryR_pos a
  have h := (hasDerivAt_id a).div (simpleBoundaryR_deriv a) hr.ne'
  convert h using 1
  · rfl
  · dsimp only [id_eq]
    have hs := simpleBoundaryR_sq a
    field_simp
    linear_combination -100*hs

theorem simpleBoundaryCurve_deriv (p v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun a : ℝ => simpleBoundaryLift (p+a • v))
      (((p.1+t*v.1)/simpleBoundaryR (p.1+t*v.1))*v.1,0,v.1,v.2) t := by
  have h₁ := ((hasDerivAt_id t).mul_const v.1).const_add p.1
  have h₂ := ((hasDerivAt_id t).mul_const v.2).const_add p.2
  have hR := (simpleBoundaryR_deriv (p.1+t*v.1)).comp t h₁
  have he (a : ℝ) : p+a • v = (p.1+a*v.1,p.2+a*v.2) := rfl
  simpa only [he,simpleBoundaryLift,simpleBoundaryR,Function.comp_def,id_eq,one_mul] using
    hR.prodMk ((hasDerivAt_const t (1/10:ℝ)).prodMk (h₁.prodMk h₂))

theorem simpleBoundaryCurve_second (p v : ℝ × ℝ) :
    HasDerivAt (deriv (fun a : ℝ => simpleBoundaryLift (p+a • v)))
      (((1/10)^2*v.1^2)/(simpleBoundaryR p.1)^3,0,0,0) 0 := by
  have he := funext (fun t => (simpleBoundaryCurve_deriv p v t).deriv)
  rw [he]
  have h₁ := ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add p.1
  have h := ((simpleBoundaryR_slope_deriv (p.1+0*v.1)).comp 0 h₁).mul_const v.1
  have h' := h.prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
    ((hasDerivAt_const (0:ℝ) v.1).prodMk (hasDerivAt_const (0:ℝ) v.2)))
  convert h' using 1
  · simp only [id_eq,Function.comp_def]
  · simp only [zero_mul,add_zero,one_mul]
    ring

theorem simpleRestrictedObjective_analyticAt_optimum {u : ℝ} (hu : SimpleParameter u) :
    AnalyticAt ℝ simpleRestrictedObjective (u,simpleRestrictedOptimum u) := by
  let p := simpleRestrictedOptimum u
  let k : ℝ × (ℝ × ℝ) → ℝ × SimpleAffineCoord := fun z => (z.1,simpleBoundaryLift z.2)
  have hk : AnalyticAt ℝ k (u,p) :=
    analyticAt_fst.prod (AnalyticAt.comp (f := Prod.snd) (x := (u,p))
      (simpleBoundaryLift_analyticAt p) analyticAt_snd)
  have hq : simpleAffineDomain (simpleBoundaryLift p) := by
    rw [simpleRestrictedOptimum_lift hu]
    exact (simpleAffineOptimum_chart hu).1
  exact AnalyticAt.comp (f:=k) (x:=(u,p)) (simpleAffineDomain_objective_analytic (u:=u) hq) hk

theorem simpleRestrictedObjective_curvature_pos {u : ℝ} (hu : SimpleParameter u)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    let p := simpleRestrictedOptimum u
    let f := fun z => simpleRestrictedObjective (u,z)
    0 < (fderiv ℝ (fderiv ℝ f) p v) v := by
  let p := simpleRestrictedOptimum u
  let f := fun z => simpleRestrictedObjective (u,z)
  let F := fun z => simpleAffineObjective (u,z)
  let q := simpleAffineOptimum u
  let g : ℝ → SimpleAffineCoord := fun t => simpleBoundaryLift (p+t • v)
  let V : SimpleAffineCoord := ((p.1/simpleBoundaryR p.1)*v.1,0,v.1,v.2)
  let a := ((1/10)^2*v.1^2)/(simpleBoundaryR p.1)^3
  have hgn : g 0=q := by simpa [g] using simpleRestrictedOptimum_lift hu
  have hq : simpleAffineDomain q := (simpleAffineOptimum_chart hu).1
  have hF : AnalyticAt ℝ F q :=
    (simpleAffineDomain_objective_analytic (u:=u) hq).comp (analyticAt_const.prod analyticAt_id)
  have hf : AnalyticAt ℝ f p :=
    (simpleRestrictedObjective_analyticAt_optimum hu).comp (analyticAt_const.prod analyticAt_id)
  have hg : AnalyticAt ℝ g 0 :=
    AnalyticAt.comp (f := fun t : ℝ => p+t • v) (x := (0:ℝ))
      (simpleBoundaryLift_analyticAt (p+0 • v)) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have hvd : HasDerivAt g V 0 := by simpa [g,V] using simpleBoundaryCurve_deriv p v 0
  have had : HasDerivAt (deriv g) (a,0,0,0) 0 := simpleBoundaryCurve_second p v
  have h := analytic_curve_second (hgn.symm ▸ hF) hg hvd had
  have hl := analytic_line_has_second (v:=v) hf
  have he : (F ∘ g) = (fun t : ℝ => f (p+t • v)) := rfl
  rw [he,hgn] at h
  change 0 < (fderiv ℝ (fderiv ℝ f) p v) v
  rw [hl.unique h]
  have hn : V ≠ 0 := by
    intro he
    apply hv
    exact congrArg (fun y : SimpleAffineCoord => y.2.2) he
  have hpos := simpleAffineObjective_curvature_pos hu (simpleAffineDomain_positive hq) hF hn
  have hN := simpleAffineOptimum_normal_nonneg hu
  have ha : 0≤a := div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg (simpleBoundaryR_pos _).le _)
  have hs : ((a,0,0,0) : SimpleAffineCoord) = a • ((1,0,0,0) : SimpleAffineCoord) := by
    ext <;> simp [smul_eq_mul]
  rw [hs,map_smul,smul_eq_mul]
  exact add_pos_of_pos_of_nonneg hpos (mul_nonneg ha hN)

end Vienna08
