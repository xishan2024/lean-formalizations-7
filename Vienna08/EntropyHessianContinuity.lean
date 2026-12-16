module

public import Vienna08.TiltedHessianLinear

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix.Norms.Operator Topology

namespace Vienna08

theorem continuous_logSegment_param (A : Coord → Operator) (hA : Continuous A) :
    Continuous (fun p : Coord × ℝ => logSegment (A p.1) p.2) := by
  unfold logSegment
  exact ((continuous_const.sub continuous_snd).smul continuous_const).add
    (continuous_snd.smul (hA.comp continuous_fst))

theorem continuousOn_logSegment_param_inv (A : Coord → Operator) (hA : Continuous A)
    {K : Set (Coord × ℝ)}
    (hK : ∀ p ∈ K, (A p.1).PosDef ∧ p.2 ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun p : Coord × ℝ => (logSegment (A p.1) p.2)⁻¹) K := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp
    (logSegment_isUnit (hK p hp).1 (hK p hp).2)).ne_zero
  have hi : ContinuousAt Ring.inverse (logSegment (A p.1) p.2).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hc : ContinuousAt (fun z : Coord × ℝ => logSegment (A z.1) z.2) p :=
    (continuous_logSegment_param A hA).continuousAt
  exact ContinuousAt.comp (f := fun z : Coord × ℝ => logSegment (A z.1) z.2)
    (x := p) (continuousAt_matrix_inv _ hi) hc

set_option maxHeartbeats 500000 in
theorem continuousAt_dLogMixed_entry (A : Coord → Operator) (hA : Continuous A)
    {q : Coord} (hq : ∀ᶠ x in 𝓝 q, (A x).PosDef) (V W : Operator) (i j : Basis) :
    ContinuousAt (fun x => dLogMixedMatrix (A x) V W i j) q := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hq
  let S : Set Coord := Metric.closedBall q (δ / 2)
  let U : Set ℝ := Icc 0 1
  let K := S ×ˢ U
  let R : Coord × ℝ → Operator := fun p => (logSegment (A p.1) p.2)⁻¹
  let F : Coord → ℝ → ℂ := fun x u =>
    ((-u) • (R (x,u) * W * R (x,u) * V * R (x,u) +
      R (x,u) * V * R (x,u) * W * R (x,u)) : Operator) i j
  have hpos (x : Coord) (hx : x ∈ S) : (A x).PosDef := by
    exact hball x (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ) hx)
  have hs : S ∈ 𝓝 q := Metric.closedBall_mem_nhds q (by linarith)
  have hqs : q ∈ S := mem_of_mem_nhds hs
  have hR : ContinuousOn R K := continuousOn_logSegment_param_inv A hA
    (fun p hp => ⟨hpos p.1 hp.1, hp.2⟩)
  have hF : ContinuousOn (fun p : Coord × ℝ => F p.1 p.2) K :=
    (operatorEntry i j).continuous.comp_continuousOn
      (continuous_snd.neg.continuousOn.smul
        (((((hR.mul continuousOn_const).mul hR).mul continuousOn_const).mul hR).add
          ((((hR.mul continuousOn_const).mul hR).mul continuousOn_const).mul hR)))
  have hI : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hI.bddAbove_image hF.norm
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have haeu : ∀ᵐ u ∂μ, u ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hu (u : ℝ) (h : u ∈ Ioc (0 : ℝ) 1) : u ∈ U := Ioc_subset_Icc_self h
  have hInt (x : Coord) (hx : x ∈ S) : IntervalIntegrable (F x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
    have hc : Continuous (fun u : ℝ => (x,u)) := continuous_const.prodMk continuous_id
    exact hF.comp hc.continuousOn (fun u h => ⟨hx,h⟩)
  have hf : ContinuousAt (fun x => ∫ u, F x u ∂μ) q := by
    apply continuousAt_of_dominated (bound := fun _ => C)
    · filter_upwards [hs] with x hx
      simpa only [μ, uIoc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)] using
        (hInt x hx).aestronglyMeasurable_restrict_uIoc
    · filter_upwards [hs] with x hx
      filter_upwards [haeu] with u hui
      exact hC ⟨(x,u), ⟨hx,hu u hui⟩, rfl⟩
    · change IntegrableOn (fun _ : ℝ => C) (Ioc 0 1)
      exact integrableOn_const (measure_Ioc_lt_top.ne)
    · filter_upwards [haeu] with u hui
      have hc : Continuous (fun x : Coord => (x,u)) := continuous_id.prodMk continuous_const
      exact (hF.comp hc.continuousOn (fun x hx => ⟨hx, hu u hui⟩)).continuousAt hs
  simpa only [dLogMixedMatrix, R, F, μ,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)] using hf

theorem continuousAt_tiltedSecondDirectional (ρ : Operator) (t : ℝ)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) (v w : Coord) :
    ContinuousAt (fun x => tiltedSecondDirectional ρ t x v w) q := by
  let A : Coord → Operator := affineState pauliBasis
  let T : Coord → Operator := fun x => partialTranspose (A x)
  let V := chartDirection pauliBasis v
  let W := chartDirection pauliBasis w
  have hA : Continuous A := continuous_pi fun i => continuous_pi fun j =>
    continuous_affineState_entry pauliBasis i j
  have hT : Continuous T := continuous_pi fun i => continuous_pi fun j => by
    exact continuous_affineState_entry pauliBasis (i.1, j.2) (j.1, i.2)
  have hN : ∀ᶠ x in 𝓝 q, x ∈ strictDomain pauliBasis :=
    strictPauliDomain_open.mem_nhds hq
  have hpA : ∀ᶠ x in 𝓝 q, (A x).PosDef :=
    hN.mono fun x hx => positiveDefinite_iff_matrix.mp hx.1
  have hpT : ∀ᶠ x in 𝓝 q, (T x).PosDef :=
    hN.mono fun x hx => positiveDefinite_iff_matrix.mp hx.2
  have h₁ : ContinuousAt (fun x => (dLogMixedMatrix (A x) V W).trace.re) q := by
    apply Complex.continuous_re.continuousAt.comp
    unfold Matrix.trace Matrix.diag
    exact tendsto_finsetSum _ fun i _ => continuousAt_dLogMixed_entry A hA hpA V W i i
  have h₂ : ContinuousAt (fun x =>
      (dLogMixedMatrix (T x) (partialTranspose V) (partialTranspose W)).trace.re) q := by
    apply Complex.continuous_re.continuousAt.comp
    unfold Matrix.trace Matrix.diag
    exact tendsto_finsetSum _ fun i _ =>
      continuousAt_dLogMixed_entry T hT hpT (partialTranspose V) (partialTranspose W) i i
  have h₃ : ContinuousAt (fun x => (ρ * dLogMixedMatrix (A x) V W).trace.re) q := by
    apply Complex.continuous_re.continuousAt.comp
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      continuousAt_const.mul (continuousAt_dLogMixed_entry A hA hpA V W j i)
  exact (h₁.neg.sub h₂).sub (continuousAt_const.mul h₃)

end Vienna08
