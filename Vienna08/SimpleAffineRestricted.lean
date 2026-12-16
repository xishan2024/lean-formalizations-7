module
public import Vienna08.SimpleAffineFeasible
public import Vienna08.SimpleActualBranches

@[expose] public section

open Filter Set Matrix
open scoped Topology ComplexOrder

namespace Vienna08
set_option maxHeartbeats 1600000

noncomputable def simpleAffineOptimum (u : ℝ) : SimpleAffineCoord :=
  simpleProjectiveToAffine (simpleOptimumRaw u)

noncomputable def simpleBoundaryLift (p : ℝ × ℝ) : SimpleAffineCoord :=
  (Real.sqrt (p.1^2+(1/10)^2),1/10,p.1,p.2)

noncomputable def simpleRestrictedOptimum (u : ℝ) : ℝ × ℝ :=
  (simpleAffineOptimum u).2.2

noncomputable def simpleRestrictedObjective (v : ℝ × (ℝ × ℝ)) : ℝ :=
  simpleAffineObjective (v.1,simpleBoundaryLift v.2)

theorem simpleBoundaryLift_analyticAt (p : ℝ × ℝ) :
    AnalyticAt ℝ simpleBoundaryLift p := by
  have hp : 0 < p.1^2+(1/10)^2 := by have h := sq_nonneg p.1; nlinarith
  have h₁ : AnalyticAt ℝ (fun p : ℝ × ℝ => Real.sqrt (p.1^2+(1/10)^2)) p :=
    AnalyticAt.comp (f := fun p : ℝ × ℝ => p.1^2+(1/10)^2) (realSqrt_analyticAt_of_pos hp)
      ((analyticAt_fst.pow 2).add analyticAt_const)
  exact h₁.prod (analyticAt_const.prod analyticAt_id)

theorem simpleAffineOptimum_chart {u : ℝ} (hu : SimpleParameter u) :
    simpleAffineDomain (simpleAffineOptimum u) ∧
    (simpleAffineOptimum u).2.1=1/10 ∧
    (simpleAffineOptimum u).1^2=(simpleAffineOptimum u).2.2.1^2+(1/10)^2 ∧
    simpleAffineDensity (simpleAffineOptimum u) = affineState pauliBasis (simpleOptimizer u) := by
  obtain ⟨hq,hmin⟩ := simpleOptimizer_spec hu
  obtain ⟨x,η,s,r,hz,heq,hr,hr1,hr2,hδ,hm,hc,hcurve⟩ := simple_optimum_actual_curve hu hq hmin
  let R := x*Real.cosh η
  let y := x*Real.sinh η
  have hx := hz.1
  have hR : 0 < R := mul_pos hx (Real.cosh_pos _)
  have hD : 0 < 1+R := by linarith
  have hC : R^2=x^2+y^2 := by dsimp [R,y]; linear_combination x^2*Real.cosh_sq_sub_sinh_sq η
  have hy : |y|<R := by
    have hc' : (|y|)^2=y^2 := sq_abs y
    nlinarith [abs_nonneg y]
  have hRaw : simpleOptimumRaw u = (R,y,x,s) := by
    unfold simpleOptimumRaw
    rw [heq]
    exact simpleRawChart_rho hD.ne'
  have hZ : 1-R/(1+R)=1/(1+R) := by field_simp; ring
  have h1 : (simpleAffineOptimum u).1<1 := by
    unfold simpleAffineOptimum
    rw [hRaw]
    exact (div_lt_one hD).mpr (by linarith)
  have hmem : simpleAffineDomain (simpleAffineOptimum u) := by
    refine ⟨h1,?_,?_,?_⟩
    · unfold simpleAffineOptimum
      rw [hRaw]
      change |y/(1+R)|<R/(1+R)
      rwa [abs_div,abs_of_pos hD,div_lt_div_iff_of_pos_right hD]
    · unfold simpleAffineOptimum
      rw [hRaw]
      exact div_pos hx hD
    · unfold simpleAffineOptimum
      rw [hRaw]
      change (x/(1+R))^2+(s/(1+R))^2 < (1-R/(1+R))^2
      rw [hZ,div_pow,div_pow,div_pow,← add_div,div_lt_div_iff_of_pos_right (pow_pos hD _)]
      simpa using hz.2
  have hY : y/(1+R)=1/10 := by
    have hδ' : (1/8:ℝ)=(1+1/4)*y/(1+R) := by simpa only [R,y,mul_assoc] using hδ
    apply (div_eq_iff hD.ne').mpr
    have hh := (eq_div_iff hD.ne').mp hδ'
    linear_combination -(4/5 : ℝ)*hh
  refine ⟨hmem,?_,?_,?_⟩
  · simpa only [simpleAffineOptimum,hRaw,simpleProjectiveToAffine] using hY
  · unfold simpleAffineOptimum
    rw [hRaw]
    change (R/(1+R))^2=(x/(1+R))^2+(1/10)^2
    rw [← hY,div_pow,div_pow,div_pow,← add_div,hC]
  · rw [simpleAffineDensity_projective (sub_pos.mpr h1).ne']
    rw [simpleAffineOptimum,hRaw,simpleProjectiveAffine_inverse hD.ne',heq]
    rfl

theorem simpleRestrictedOptimum_lift {u : ℝ} (hu : SimpleParameter u) :
    simpleBoundaryLift (simpleRestrictedOptimum u) = simpleAffineOptimum u := by
  obtain ⟨hdom,hy,hz,he⟩ := simpleAffineOptimum_chart hu
  let q := simpleAffineOptimum u
  have hp : 0 ≤ q.1 := (abs_nonneg _).trans hdom.2.1.le
  change (Real.sqrt (q.2.2.1^2+(1/10)^2),1/10,q.2.2) = q
  rw [← hz, Real.sqrt_sq hp,← hy]

theorem simpleAffineCandidate_ge_optimum {u : ℝ} (hu : SimpleParameter u)
    {q : SimpleAffineCoord} (hdom : simpleAffineDomain q)
    (hc : q.2.2.1^2+q.2.1^2 ≤ q.1^2) :
    simpleAffineObjective (u,simpleAffineOptimum u) ≤ simpleAffineObjective (u,q) := by
  obtain ⟨hdom0,hy,hz,ha⟩ := simpleAffineOptimum_chart hu
  obtain ⟨hq,hmin⟩ := simpleOptimizer_spec hu
  let q' := pauliCoordinates (simpleAffineDensity q)
  have hPPT := simpleAffineDomain_ppt hdom hc
  have heq' : affineState pauliBasis q' = simpleAffineDensity q :=
    affinePauli_reconstruct hPPT.1.1.1 hPPT.1.2
  have hq' : q' ∈ pptPauliDomain := by
    change isPPT (affineState pauliBasis q')
    rwa [heq']
  have hρ := positiveSemidefinite_iff_matrix.mp (simpleSpectrumFamily_density hu).1
  have hcmp : extendedEntropyObjective (simpleSpectrumFamily u) (simpleOptimizer u) ≤
      extendedEntropyObjective (simpleSpectrumFamily u) q' := hmin hq'
  rw [extendedEntropyObjective_strict hρ (simpleOptimizer_positive hu),
    extendedEntropyObjective_strict hρ (positiveDefinite_iff_matrix.mpr (by rw [heq']; exact simpleAffineDomain_positive hdom))] at hcmp
  have hh := EReal.coe_le_coe_iff.mp hcmp
  change -traceLog (simpleSpectrumFamily u) (affineState pauliBasis (simpleOptimizer u)) ≤
    -traceLog (simpleSpectrumFamily u) (affineState pauliBasis q') at hh
  unfold simpleAffineObjective
  rwa [ha,← heq']

theorem simpleRestrictedOptimum_localMin {u : ℝ} (hu : SimpleParameter u) :
    IsLocalMin (fun p => simpleRestrictedObjective (u,p)) (simpleRestrictedOptimum u) := by
  let p := simpleRestrictedOptimum u
  have hp : simpleBoundaryLift p ∈ {q | simpleAffineDomain q} := by
    rw [simpleRestrictedOptimum_lift hu]
    exact (simpleAffineOptimum_chart hu).1
  have hn := (simpleBoundaryLift_analyticAt p).continuousAt.tendsto (simpleAffineDomain_isOpen.mem_nhds hp)
  filter_upwards [hn] with z hz
  have hcone : (simpleBoundaryLift z).2.2.1^2+(simpleBoundaryLift z).2.1^2 ≤ (simpleBoundaryLift z).1^2 := by
    change z.1^2+(1/10)^2 ≤ Real.sqrt (z.1^2+(1/10)^2)^2
    rw [Real.sq_sqrt (by positivity)]
  change simpleAffineObjective (u,simpleBoundaryLift p) ≤ simpleAffineObjective (u,simpleBoundaryLift z)
  rw [simpleRestrictedOptimum_lift hu]
  exact simpleAffineCandidate_ge_optimum hu hz hcone

theorem simpleAffineOptimum_normal_nonneg {u : ℝ} (hu : SimpleParameter u) :
    0 ≤ (fderiv ℝ (fun q => simpleAffineObjective (u,q)) (simpleAffineOptimum u)) (1,0,0,0) := by
  let q := simpleAffineOptimum u
  let f := fun p => simpleAffineObjective (u,p)
  let v : SimpleAffineCoord := (1,0,0,0)
  let g : ℝ → SimpleAffineCoord := fun t => q+t • v
  have hg₀ : g 0=q := by simp [g]
  obtain ⟨hdom,hy,hz,he⟩ := simpleAffineOptimum_chart hu
  have hQ : q.1 ≥ 0 := (abs_nonneg _).trans hdom.2.1.le
  have hgD : HasDerivAt g v 0 := by
    simpa only [g,id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add q)
  have hfn : AnalyticAt ℝ f q := by
    apply (simpleAffineDomain_objective_analytic (u:=u) hdom).comp
      (analyticAt_const.prod analyticAt_id)
  have hFn : HasFDerivAt f (fderiv ℝ f q) (g 0) := hg₀.symm ▸ hfn.differentiableAt.hasFDerivAt
  have hh := hFn.comp_hasDerivAt 0 hgD
  have hlocal : IsLocalMinOn (f ∘ g) (Ici 0) 0 := by
    have hn : ∀ᶠ t : ℝ in 𝓝 0, simpleAffineDomain (g t) := by
      have hq : g 0 ∈ {p | simpleAffineDomain p} := by rw [hg₀]; exact hdom
      exact hgD.continuousAt.tendsto (simpleAffineDomain_isOpen.mem_nhds hq)
    filter_upwards [nhdsWithin_le_nhds hn, self_mem_nhdsWithin (s:=Ici (0:ℝ))] with t ht htn
    have hcone : (g t).2.2.1^2+(g t).2.1^2 ≤ (g t).1^2 := by
      change (q.2.2.1+t*0)^2+(q.2.1+t*0)^2 ≤ (q.1+t*1)^2
      change 0 ≤ t at htn
      simp only [mul_zero,add_zero,mul_one]
      rw [show q.2.1=1/10 from hy,← show q.1^2=q.2.2.1^2+(1/10)^2 from hz]
      nlinarith
    change f (g 0) ≤ f (g t)
    rw [hg₀]
    exact simpleAffineCandidate_ge_optimum hu ht hcone
  have hT : (1:ℝ) ∈ posTangentConeAt (Ici 0) (0:ℝ) := by
    rw [one_mem_posTangentConeAt_iff_mem_closure,
      inter_eq_left.mpr Ioi_subset_Ici_self,closure_Ioi]
    exact self_mem_Ici
  exact (by simpa using hlocal.hasFDerivWithinAt_nonneg hh.hasFDerivAt.hasFDerivWithinAt hT)

end Vienna08
