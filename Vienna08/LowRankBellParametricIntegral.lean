module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open Filter Set MeasureTheory Metric
open scoped Topology Interval
namespace Vienna08
set_option maxHeartbeats 1500000

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrating a jointly continuous family with jointly continuous parameter
derivative over a fixed compact interval preserves C¹ on its open parameter
domain. Time clipping can be used to obtain the required continuous extension
outside the integration interval. -/
theorem lowRank_contDiffOn_intervalIntegral_of_continuous_param_deriv
    {S : Set X} (hS : IsOpen S) {F : X → ℝ → E} {G : X → ℝ → X →L[ℝ] E}
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ (univ : Set ℝ)))
    (hG : ContinuousOn (Function.uncurry G) (S ×ˢ (univ : Set ℝ)))
    (hder : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (fun z => F z t) (G x t) x) :
    ContDiffOn ℝ 1 (fun x => ∫ t in (0:ℝ)..1, F x t) S := by
  have hf (x : X) (hx : x ∈ S) : Continuous (F x) := by
    exact hF.comp_continuous (continuous_const.prodMk continuous_id) (fun t => ⟨hx, mem_univ t⟩)
  have hg (x : X) (hx : x ∈ S) : Continuous (G x) := by
    exact hG.comp_continuous (continuous_const.prodMk continuous_id) (fun t => ⟨hx, mem_univ t⟩)
  have hd (x : X) (hx : x ∈ S) :
      HasFDerivAt (fun z => ∫ t in (0:ℝ)..1, F z t) (∫ t in (0:ℝ)..1, G x t) x := by
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hx)
    have hc : closedBall x (r/2) ⊆ S := (closedBall_subset_ball (by linarith)).trans hball
    have hK : IsCompact (closedBall x (r/2) ×ˢ Icc (0:ℝ) 1) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    obtain ⟨M,hM⟩ := hK.bddAbove_image
      ((hG.mono (by intro p hp; exact ⟨hc hp.1,mem_univ _⟩)).norm)
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := ball x (r/2)) (bound := fun _ => M) (ball_mem_nhds _ (by positivity))
      ?_ ((hf x hx).intervalIntegrable 0 1) (hg x hx).aestronglyMeasurable
      ?_ intervalIntegrable_const ?_
    · filter_upwards [hS.mem_nhds hx] with y hy
      exact (hf y hy).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro t ht y hy
      have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self
        (by simpa only [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht)
      have hyt : (y,t) ∈ closedBall x (r/2) ×ˢ Icc (0:ℝ) 1 := ⟨ball_subset_closedBall hy,ht'⟩
      exact hM (mem_image_of_mem _ hyt)
    · apply Filter.Eventually.of_forall
      intro t ht y hy
      have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self
        (by simpa only [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht)
      exact hder y (hc (ball_subset_closedBall hy)) t ht'
  have hcont : ContinuousOn (fun x => ∫ t in (0:ℝ)..1, G x t) S := by
    rw [continuousOn_iff_continuous_restrict]
    have hgc : Continuous (Function.uncurry (fun (x : S) t => G x t)) := by
      exact hG.comp_continuous (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
        (fun ⟨x,t⟩ => ⟨x.property,mem_univ t⟩)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc 0 1
  have h1 : (1 : WithTop ℕ∞) = 0+1 := by norm_num
  rw [h1,contDiffOn_succ_iff_fderiv_of_isOpen hS]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact contDiffOn_zero.mpr (hcont.congr (fun x hx => (hd x hx).fderiv))

#print axioms lowRank_contDiffOn_intervalIntegral_of_continuous_param_deriv
end Vienna08
