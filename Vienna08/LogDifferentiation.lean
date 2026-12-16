module

public import Vienna08.LogUniform

@[expose] public section

open scoped ComplexOrder Matrix.Norms.Operator Topology
open Set Filter Matrix MeasureTheory

namespace Vienna08

noncomputable def operatorEntry (i j : Basis) : Operator →L[ℝ] ℂ :=
  let L₁ : (Basis → Basis → ℂ) →ₗ[ℝ] (Basis → ℂ) := LinearMap.proj i
  let L₂ : (Basis → ℂ) →ₗ[ℝ] ℂ := LinearMap.proj j
  let L : Operator →ₗ[ℝ] ℂ := L₂.comp L₁
  L.toContinuousLinearMap

@[simp] theorem operatorEntry_apply (i j : Basis) (A : Operator) :
    operatorEntry i j A = A i j := rfl

theorem continuousOn_logSegmentLine_inv (A V : Operator) {K : Set (ℝ × ℝ)}
    (hK : ∀ p ∈ K, IsUnit (logSegmentLine A V p)) :
    ContinuousOn (fun p => (logSegmentLine A V p)⁻¹) K := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp (hK p hp)).ne_zero
  have hinv : ContinuousAt Ring.inverse (logSegmentLine A V p).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  exact (continuousAt_matrix_inv _ hinv).comp (continuous_logSegmentLine A V).continuousAt

set_option maxHeartbeats 800000 in
theorem hasDerivAt_resolventLog_entry {A : Operator} (hA : A.PosDef)
    (V : Operator) (i j : Basis) :
    HasDerivAt (fun t : ℝ => resolventLog (A + t • V) i j)
      (∫ u in (0 : ℝ)..1, (((logSegment A u)⁻¹ * V) * (logSegment A u)⁻¹) i j) 0 := by
  obtain ⟨δ,hδ,hunit⟩ := logSegmentLine_uniform_unit hA V
  let S := Metric.closedBall (0 : ℝ) δ
  let K := S ×ˢ Icc (0 : ℝ) 1
  let I : ℝ × ℝ → Operator := fun p => (logSegmentLine A V p)⁻¹
  let F : ℝ → ℝ → ℂ := fun t u => logIntegrand (A + t • V) u i j
  let G : ℝ → ℝ → ℂ := fun t u => (I (t,u) * V * I (t,u)) i j
  have hs : S ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 hδ
  have h0 : (0 : ℝ) ∈ S := mem_of_mem_nhds hs
  have hi : ContinuousOn I K :=
    continuousOn_logSegmentLine_inv A V (fun p hp => hunit p.1 hp.1 p.2 hp.2)
  have hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) K := by
    have ha : Continuous (fun p : ℝ × ℝ => A + p.1 • V - 1) :=
      (continuous_const.add (continuous_fst.smul continuous_const)).sub continuous_const
    exact (operatorEntry i j).continuous.comp_continuousOn (ha.continuousOn.mul hi)
  have hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) K :=
    (operatorEntry i j).continuous.comp_continuousOn ((hi.mul continuousOn_const).mul hi)
  have hsF (t : ℝ) (ht : t ∈ S) : IntervalIntegrable (F t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
    have hc : Continuous (fun u : ℝ => (t,u)) := continuous_const.prodMk continuous_id
    have hm : MapsTo (fun u : ℝ => (t,u)) (Icc (0 : ℝ) 1) K := fun u hu => ⟨ht,hu⟩
    change ContinuousOn ((fun p : ℝ × ℝ => F p.1 p.2) ∘ fun u : ℝ => (t,u)) _
    exact hF.comp hc.continuousOn hm
  have hsG : IntervalIntegrable (G 0) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
    have hc : Continuous (fun u : ℝ => ((0 : ℝ),u)) := continuous_const.prodMk continuous_id
    have hm : MapsTo (fun u : ℝ => ((0 : ℝ),u)) (Icc (0 : ℝ) 1) K := fun u hu => ⟨h0,hu⟩
    change ContinuousOn ((fun p : ℝ × ℝ => G p.1 p.2) ∘ fun u : ℝ => ((0 : ℝ),u)) _
    exact hG.comp hc.continuousOn hm
  have hK : IsCompact K := (isCompact_closedBall 0 δ).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hK.bddAbove_image hG.norm
  have hle (u : ℝ) (hu : u ∈ uIoc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ S) : ‖G t u‖ ≤ C := by
    have hu' : u ∈ Icc (0 : ℝ) 1 :=
      (Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ Set.uIoc_subset_uIcc hu
    exact hC ⟨(t,u), ⟨ht,hu'⟩,rfl⟩
  have hder (u : ℝ) (hu : u ∈ uIoc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun x => F x u) (G t u) t := by
    have hu' : u ∈ Icc (0 : ℝ) 1 :=
      (Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ Set.uIoc_subset_uIcc hu
    exact (operatorEntry i j).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_logIntegrand_at A V t u (hunit t ht u hu'))
  have hD := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (x₀ := (0 : ℝ)) (a := (0 : ℝ)) (b := (1 : ℝ))
    (μ := volume) (bound := fun _ => C) hs
    ((show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ S from hs).mono fun t ht => (hsF t ht).aestronglyMeasurable_restrict_uIoc)
    (hsF 0 h0) hsG.aestronglyMeasurable_restrict_uIoc
    (Eventually.of_forall hle) intervalIntegrable_const (Eventually.of_forall hder)).2
  simpa only [F, G, I, logIntegrand, resolventLog, logSegmentLine, zero_smul, add_zero] using hD

end Vienna08
