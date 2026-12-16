module

public import Vienna08.TiltedGradientBijection

@[expose] public section

open scoped ComplexOrder Matrix.Norms.Operator Topology
open Matrix Set Filter MeasureTheory

namespace Vienna08

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_logMixedHessianKernel (A V W : Operator) (x u : ℝ)
    (h : IsUnit (logSegmentLine A W (x,u))) :
    let R := (logSegmentLine A W (x,u))⁻¹
    HasDerivAt (fun t : ℝ =>
      (logSegmentLine A W (t,u))⁻¹ * V * (logSegmentLine A W (t,u))⁻¹)
      ((-u) • (R * W * R * V * R + R * V * R * W * R)) x := by
  let R := (logSegmentLine A W (x,u))⁻¹
  have hi := hasDerivAt_logSegmentLine_inv A W x u h
  have hd := (hi.mul (hasDerivAt_const x V)).mul hi
  change HasDerivAt _ ((-(u • (R * W * R)) * V + R * 0) * R +
    (R * V) * -(u • (R * W * R))) x at hd
  convert hd using 1
  simp only [mul_zero, add_zero, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]
  simp only [neg_smul, smul_add, R]

set_option maxHeartbeats 800000 in
theorem hasDerivAt_dLog_mixed_entry {A : Operator} (hA : A.PosDef)
    (V W : Operator) (i j : Basis) :
    HasDerivAt (fun t : ℝ => dLog (A + t • W) V i j)
      (∫ u in (0 : ℝ)..1, ((-u) • ((logSegment A u)⁻¹ * W * (logSegment A u)⁻¹ * V * (logSegment A u)⁻¹ +
        (logSegment A u)⁻¹ * V * (logSegment A u)⁻¹ * W * (logSegment A u)⁻¹) : Operator) i j) 0 := by
  obtain ⟨δ,hδ,hunit⟩ := logSegmentLine_uniform_unit hA W
  let S := Metric.closedBall (0 : ℝ) δ
  let K := S ×ˢ Icc (0 : ℝ) 1
  let I : ℝ × ℝ → Operator := fun p => (logSegmentLine A W p)⁻¹
  let F : ℝ → ℝ → ℂ := fun t u => (I (t,u) * V * I (t,u)) i j
  let G : ℝ → ℝ → ℂ := fun t u =>
    ((-u) • (I (t,u) * W * I (t,u) * V * I (t,u) +
      I (t,u) * V * I (t,u) * W * I (t,u)) : Operator) i j
  have hs : S ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 hδ
  have h0 : (0 : ℝ) ∈ S := mem_of_mem_nhds hs
  have hi : ContinuousOn I K :=
    continuousOn_logSegmentLine_inv A W (fun p hp => hunit p.1 hp.1 p.2 hp.2)
  have hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) K :=
    (operatorEntry i j).continuous.comp_continuousOn ((hi.mul continuousOn_const).mul hi)
  have hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) K :=
    (operatorEntry i j).continuous.comp_continuousOn
      (continuous_snd.neg.continuousOn.smul
        (((((hi.mul continuousOn_const).mul hi).mul continuousOn_const).mul hi).add
          ((((hi.mul continuousOn_const).mul hi).mul continuousOn_const).mul hi)))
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
      (hasDerivAt_logMixedHessianKernel A V W t u (hunit t ht u hu'))
  have hD := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (x₀ := (0 : ℝ)) (a := (0 : ℝ)) (b := (1 : ℝ))
    (μ := volume) (bound := fun _ => C) hs
    ((show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ S from hs).mono fun t ht => (hsF t ht).aestronglyMeasurable_restrict_uIoc)
    (hsF 0 h0) hsG.aestronglyMeasurable_restrict_uIoc
    (Eventually.of_forall hle) intervalIntegrable_const (Eventually.of_forall hder)).2
  simpa only [F, G, I, dLog, logSegmentLine, zero_smul, add_zero] using hD

noncomputable def dLogMixedMatrix (A V W : Operator) : Operator :=
  fun i j => ∫ u in (0 : ℝ)..1,
    let R := (logSegment A u)⁻¹
    ((-u) • (R * W * R * V * R + R * V * R * W * R) : Operator) i j

theorem dLogMixedMatrix_symm (A V W : Operator) :
    dLogMixedMatrix A V W = dLogMixedMatrix A W V := by
  ext i j
  unfold dLogMixedMatrix
  apply intervalIntegral.integral_congr
  intro u _
  dsimp
  rw [add_comm]

theorem dLogMixedMatrix_diag (A V : Operator) :
    dLogMixedMatrix A V V = dLogCurvatureMatrix A V := by
  ext i j
  unfold dLogMixedMatrix dLogCurvatureMatrix
  apply intervalIntegral.integral_congr
  intro u _
  let R := (logSegment A u)⁻¹
  let T := R * V * R * V * R
  change ((-u) • (T + T) : Operator) i j = ((-2 * u) • T : Operator) i j
  rw [smul_add, ← add_smul, show -u + -u = -2*u by ring]

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_trace_dLog_mixed {A : Operator} (hA : A.PosDef) (ρ V W : Operator) :
    HasDerivAt (fun t : ℝ => (ρ * dLog (A + t • W) V).trace.re)
      (ρ * dLogMixedMatrix A V W).trace.re 0 := by
  have hs : HasDerivAt
      (fun t : ℝ => ∑ i : Basis, ∑ j : Basis, ρ i j * dLog (A + t • W) V j i)
      (∑ i : Basis, ∑ j : Basis, ρ i j * dLogMixedMatrix A V W j i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_dLog_mixed_entry hA V W j i).const_smul (ρ i j)
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
  simpa only [Function.comp_def, Complex.reCLM_apply, Matrix.trace,
    Matrix.diag, Matrix.mul_apply] using h

end Vienna08
