module
public import Vienna08.RepeatedOptimizerAnalytic

@[expose] public section
open Set Filter
open scoped Topology
namespace Vienna08
set_option maxHeartbeats 850000

noncomputable def repeatedOptimumRadius (u : ℝ) : ℝ :=
  repeatedRadius (repeatedOptimumZ u).1 (repeatedOptimumZ u).2

noncomputable def repeatedOptimumY (u : ℝ) : ℝ := repeatedLogY (repeatedOptimumRadius u)

noncomputable def repeatedOptimumZlog (u : ℝ) : ℝ :=
  repeatedRationalZ (1/4) (1/2) u (repeatedOptimumZ u).1 (repeatedOptimumZ u).2
    (repeatedOptimumRadius u)

theorem repeatedOptimumRadius_range {u : ℝ} (hu : RepeatedParameter u) :
    0 < repeatedOptimumRadius u ∧ repeatedOptimumRadius u < 1 := by
  have h := (repeatedOptimumZ_spec hu).1
  exact ⟨repeatedRadius_pos h.1, repeatedRadius_lt_one h.1 h.2⟩

theorem repeatedOptimumRadius_analyticAt {u : ℝ} (hu : RepeatedParameter u) :
    AnalyticAt ℝ repeatedOptimumRadius u := by
  have h := repeatedOptimumZ_analyticAt hu
  have hS : AnalyticAt ℝ (fun t => (repeatedOptimumZ t).2) u :=
    AnalyticAt.comp (f := repeatedOptimumZ) (x := u) analyticAt_snd h
  have hX : AnalyticAt ℝ (fun t => (repeatedOptimumZ t).1) u :=
    AnalyticAt.comp (f := repeatedOptimumZ) (x := u) analyticAt_fst h
  have hx : 0 < (repeatedOptimumZ u).1 := (repeatedOptimumZ_spec hu).1.1
  exact AnalyticAt.comp
    (f := fun t => (repeatedOptimumZ t).2^2+(repeatedOptimumZ t).1^2) (x := u)
    (realSqrt_analyticAt_of_pos (by positivity)) ((hS.pow 2).add (hX.pow 2))

theorem repeatedOptimumY_analyticAt {u : ℝ} (hu : RepeatedParameter u) :
    AnalyticAt ℝ repeatedOptimumY u := by
  have h := repeatedOptimumRadius_analyticAt hu
  exact (analyticAt_const.add h).div (analyticAt_const.sub h)
    (sub_ne_zero.mpr (ne_of_gt (repeatedOptimumRadius_range hu).2))

theorem repeatedOptimumY_pos {u : ℝ} (hu : RepeatedParameter u) :
    0 < repeatedOptimumY u := by
  obtain ⟨h₀,h₁⟩ := repeatedOptimumRadius_range hu
  unfold repeatedOptimumY repeatedLogY
  exact div_pos (by linarith) (sub_pos.mpr h₁)

theorem repeatedOptimumZlog_eq_log {u : ℝ} (hu : RepeatedParameter u) :
    repeatedOptimumZlog u = Real.log (repeatedOptimumY u) := by
  obtain ⟨hmem,hmin⟩ := repeatedOptimizer_spec hu
  obtain ⟨x,s,r,hdom,hq,hr,hr1,hs,_,_,_,_,he⟩ := repeated_optimum_curvePoint hu hmem hmin
  have hZ : repeatedOptimumZ u = (x,s) := by
    unfold repeatedOptimumZ
    rw [hq, repeatedChartCoordinates_rho hdom.1]
  have hR : repeatedOptimumRadius u = r := by
    unfold repeatedOptimumRadius
    rw [hZ]
    have h := repeatedRadius_sq x s
    have hp := repeatedRadius_pos (s := s) hdom.1
    change repeatedRadius x s = r
    nlinarith [mul_pos (show 0 < repeatedRadius x s+r by positivity)
      (show 0 < repeatedRadius x s+r by positivity)]
  simpa only [repeatedOptimumZlog,repeatedOptimumY,hZ,hR] using he

theorem repeatedOptimumZlog_hasDerivAt {u : ℝ} (hu : RepeatedParameter u) :
    HasDerivAt repeatedOptimumZlog (deriv repeatedOptimumY u / repeatedOptimumY u) u := by
  have hd := (repeatedOptimumY_analyticAt hu).differentiableAt.hasDerivAt.log (repeatedOptimumY_pos hu).ne'
  apply hd.congr_of_eventuallyEq
  have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  have h : ∀ᶠ t in 𝓝 u, RepeatedParameter t := ho.mem_nhds hu
  exact h.mono fun _ ht => repeatedOptimumZlog_eq_log ht

theorem repeatedOptimumZlog_analyticAt {u : ℝ} (hu : RepeatedParameter u) :
    AnalyticAt ℝ repeatedOptimumZlog u := by
  apply ((repeatedOptimumY_analyticAt hu).log (repeatedOptimumY_pos hu)).congr
  have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  have h : ∀ᶠ t in 𝓝 u, RepeatedParameter t := ho.mem_nhds hu
  exact h.mono fun _ ht => (repeatedOptimumZlog_eq_log ht).symm

theorem repeatedOptimumY_not_constant {S : Set ℝ} (hS : ∀ u ∈ S, RepeatedParameter u)
    (hc : IsPreconnected S) (hn : S.Nontrivial) :
    ¬ ∃ y : ℝ, ∀ u ∈ S, repeatedOptimumY u = y := by
  rintro ⟨y,hy⟩
  obtain ⟨u,hu⟩ := hn.nonempty
  apply repeatedOptimum_radius_not_constant hS hc hn
  refine ⟨repeatedOptimumRadius u,?_⟩
  intro t ht
  have h₀ := (repeatedOptimumRadius_range (hS u hu)).2
  have h₁ := (repeatedOptimumRadius_range (hS t ht)).2
  have he := (hy t ht).trans (hy u hu).symm
  change repeatedLogY (repeatedOptimumRadius t) = repeatedLogY (repeatedOptimumRadius u) at he
  unfold repeatedLogY at he
  have hm := (div_eq_div_iff (sub_ne_zero.mpr (ne_of_gt h₁))
    (sub_ne_zero.mpr (ne_of_gt h₀))).mp he
  change repeatedOptimumRadius t = repeatedOptimumRadius u
  linear_combination hm/2

end Vienna08
