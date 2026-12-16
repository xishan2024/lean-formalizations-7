module

public import Vienna08.TracePairing

@[expose] public section

open scoped ComplexOrder Matrix.Norms.Operator Topology
open Matrix Set Filter MeasureTheory

namespace Vienna08

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_logSegmentLine_inv (A V : Operator) (x u : ℝ)
    (h : IsUnit (logSegmentLine A V (x,u))) :
    HasDerivAt (fun t : ℝ => (logSegmentLine A V (t,u))⁻¹)
      (-(u • ((logSegmentLine A V (x,u))⁻¹ * V *
        (logSegmentLine A V (x,u))⁻¹))) x := by
  let B := logSegmentLine A V (x,u)
  have h₀ := hasDerivAt_operatorInv_line B (u • V) h
  let F : ℝ → Operator := fun t => (B + t • (u • V))⁻¹
  change HasDerivAt F _ 0 at h₀
  have ht : HasDerivAt (fun t : ℝ => t - x) 1 x := by
    simpa only [id_eq] using (hasDerivAt_id x).sub_const x
  have h₀' : HasDerivAt F (-(B⁻¹ * (u • V) * B⁻¹)) (x - x) := by simpa only [sub_self] using h₀
  have hc := HasDerivAt.scomp (h := fun t : ℝ => t - x) x h₀' ht
  have he : (F ∘ fun t : ℝ => t - x) = fun t : ℝ => (logSegmentLine A V (t,u))⁻¹ := by
    funext t
    change (logSegment (A + x • V) u + (t-x) • (u • V))⁻¹ =
      (logSegment (A + t • V) u)⁻¹
    rw [← logSegment_operator_line, add_assoc, ← add_smul, show x + (t - x) = t by ring]
  rw [he] at hc
  simpa only [B, one_smul, Matrix.mul_smul, Matrix.smul_mul] using hc

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_logHessianKernel (A V : Operator) (x u : ℝ)
    (h : IsUnit (logSegmentLine A V (x,u))) :
    HasDerivAt (fun t : ℝ =>
      (logSegmentLine A V (t,u))⁻¹ * V * (logSegmentLine A V (t,u))⁻¹)
      ((-2 * u) • ((logSegmentLine A V (x,u))⁻¹ * V *
        (logSegmentLine A V (x,u))⁻¹ * V * (logSegmentLine A V (x,u))⁻¹)) x := by
  let R := (logSegmentLine A V (x,u))⁻¹
  have hi := hasDerivAt_logSegmentLine_inv A V x u h
  have hd := (hi.mul (hasDerivAt_const x V)).mul hi
  change HasDerivAt _ ((-(u • (R * V * R)) * V + R * 0) * R +
    (R * V) * -(u • (R * V * R))) x at hd
  convert hd using 1
  simp only [mul_zero, add_zero, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]
  rw [← neg_add, ← add_smul, ← neg_smul]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem hasDerivAt_dLog_entry {A : Operator} (hA : A.PosDef)
    (V : Operator) (i j : Basis) :
    HasDerivAt (fun t : ℝ => dLog (A + t • V) V i j)
      (∫ u in (0 : ℝ)..1, ((-2 * u) • ((logSegment A u)⁻¹ * V * (logSegment A u)⁻¹ * V * (logSegment A u)⁻¹) : Operator) i j) 0 := by
  obtain ⟨δ,hδ,hunit⟩ := logSegmentLine_uniform_unit hA V
  let S := Metric.closedBall (0 : ℝ) δ
  let K := S ×ˢ Icc (0 : ℝ) 1
  let I : ℝ × ℝ → Operator := fun p => (logSegmentLine A V p)⁻¹
  let F : ℝ → ℝ → ℂ := fun t u => (I (t,u) * V * I (t,u)) i j
  let G : ℝ → ℝ → ℂ := fun t u =>
    ((-2 * u) • (I (t,u) * V * I (t,u) * V * I (t,u)) : Operator) i j
  have hs : S ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 hδ
  have h0 : (0 : ℝ) ∈ S := mem_of_mem_nhds hs
  have hi : ContinuousOn I K :=
    continuousOn_logSegmentLine_inv A V (fun p hp => hunit p.1 hp.1 p.2 hp.2)
  have hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) K :=
    (operatorEntry i j).continuous.comp_continuousOn ((hi.mul continuousOn_const).mul hi)
  have hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) K :=
    (operatorEntry i j).continuous.comp_continuousOn
      ((continuous_const.mul continuous_snd).continuousOn.smul
        ((((hi.mul continuousOn_const).mul hi).mul continuousOn_const).mul hi))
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
      (hasDerivAt_logHessianKernel A V t u (hunit t ht u hu'))
  have hD := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (x₀ := (0 : ℝ)) (a := (0 : ℝ)) (b := (1 : ℝ))
    (μ := volume) (bound := fun _ => C) hs
    ((show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ S from hs).mono fun t ht => (hsF t ht).aestronglyMeasurable_restrict_uIoc)
    (hsF 0 h0) hsG.aestronglyMeasurable_restrict_uIoc
    (Eventually.of_forall hle) intervalIntegrable_const (Eventually.of_forall hder)).2
  simpa only [F, G, I, dLog, logSegmentLine, zero_smul, add_zero] using hD

noncomputable def dLogCurvatureMatrix (A V : Operator) : Operator :=
  fun i j => ∫ u in (0 : ℝ)..1,
    ((-2 * u) • ((logSegment A u)⁻¹ * V * (logSegment A u)⁻¹ * V *
      (logSegment A u)⁻¹) : Operator) i j

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_trace_dLog {A : Operator} (hA : A.PosDef) (ρ V : Operator) :
    HasDerivAt (fun t : ℝ => (ρ * dLog (A + t • V) V).trace.re)
      (ρ * dLogCurvatureMatrix A V).trace.re 0 := by
  have hs : HasDerivAt
      (fun t : ℝ => ∑ i : Basis, ∑ j : Basis, ρ i j * dLog (A + t • V) V j i)
      (∑ i : Basis, ∑ j : Basis, ρ i j * dLogCurvatureMatrix A V j i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_dLog_entry hA V j i).const_smul (ρ i j)
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
  simpa only [Function.comp_def, Complex.reCLM_apply, Matrix.trace,
    Matrix.diag, Matrix.mul_apply] using h

noncomputable def tracePairingCLM (ρ : Operator) : Operator →L[ℝ] ℝ :=
  let L : Operator →ₗ[ℝ] ℝ :=
    { toFun := fun A => (ρ * A).trace.re
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := fun r A => by
        rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, RingHom.id_apply] }
  L.toContinuousLinearMap

@[simp] theorem tracePairingCLM_apply (ρ A : Operator) :
    tracePairingCLM ρ A = (ρ * A).trace.re := rfl

set_option backward.isDefEq.respectTransparency false in
theorem trace_dLogCurvature_eq_neg {A : Operator} (hA : A.PosDef) (ρ V : Operator) :
    (ρ * dLogCurvatureMatrix A V).trace.re = -traceLogCurvature ρ A V := by
  let R : ℝ → Operator := fun u => (logSegment A u)⁻¹
  let F : ℝ → Operator := fun u => (-2 * u) • (R u * V * R u * V * R u)
  have hR : ContinuousOn R (Icc (0 : ℝ) 1) := continuousOn_logSegment_inv hA
  have hF : ContinuousOn F (Icc (0 : ℝ) 1) :=
    (continuous_const.mul continuous_id).continuousOn.smul
      ((((hR.mul continuousOn_const).mul hR).mul continuousOn_const).mul hR)
  have hI : IntervalIntegrable F volume 0 1 :=
    hF.intervalIntegrable_of_Icc zero_le_one
  have hM : dLogCurvatureMatrix A V = ∫ u in (0 : ℝ)..1, F u := by
    ext i j
    exact (operatorEntry i j).intervalIntegral_comp_comm hI
  change tracePairingCLM ρ (dLogCurvatureMatrix A V) = _
  rw [hM, ← (tracePairingCLM ρ).intervalIntegral_comp_comm hI]
  unfold traceLogCurvature
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u _
  change tracePairingCLM ρ ((-2 * u) • (R u * V * R u * V * R u)) =
    -((2 * u) * (ρ * (R u * V * R u * V * R u)).trace.re)
  rw [map_smul, tracePairingCLM_apply, smul_eq_mul]
  ring

theorem hasDerivAt_trace_dLog_neg_curvature {A : Operator} (hA : A.PosDef) (ρ V : Operator) :
    HasDerivAt (fun t : ℝ => (ρ * dLog (A + t • V) V).trace.re)
      (-traceLogCurvature ρ A V) 0 := by
  rw [← trace_dLogCurvature_eq_neg hA]
  exact hasDerivAt_trace_dLog hA ρ V

theorem deriv_negTraceLog_line (A ρ V : Operator) {x : ℝ} (h : (A + x • V).PosDef) :
    deriv (fun t : ℝ => -traceLog ρ (A + t • V)) x =
      -(ρ * dLog (A + x • V) V).trace.re := by
  let F : ℝ → ℝ := fun t => -traceLog ρ (A + x • V + t • V)
  have hF : HasDerivAt F (-(ρ * dLog (A + x • V) V).trace.re) 0 :=
    (hasDerivAt_traceLog h ρ V).neg
  have ht : HasDerivAt (fun t : ℝ => t - x) 1 x := by
    simpa only [id_eq] using (hasDerivAt_id x).sub_const x
  have hF' : HasDerivAt F (-(ρ * dLog (A + x • V) V).trace.re) (x - x) := by
    simpa only [sub_self] using hF
  have hc := HasDerivAt.scomp (h := fun t : ℝ => t - x) x hF' ht
  have he : (F ∘ fun t : ℝ => t - x) = fun t : ℝ => -traceLog ρ (A + t • V) := by
    funext t
    dsimp only [F, Function.comp_apply]
    rw [add_assoc, ← add_smul, show x + (t - x) = t by ring]
  rw [he, one_smul] at hc
  exact hc.deriv

theorem hasDerivAt_deriv_negTraceLog_line {A ρ V : Operator} (hA : A.PosDef)
    (hline : ∀ᶠ t : ℝ in 𝓝 0, (A + t • V).PosDef) :
    HasDerivAt (deriv (fun t : ℝ => -traceLog ρ (A + t • V)))
      (traceLogCurvature ρ A V) 0 := by
  have hd := (hasDerivAt_trace_dLog_neg_curvature hA ρ V).neg
  rw [neg_neg] at hd
  exact hd.congr_of_eventuallyEq (hline.mono fun x hx => deriv_negTraceLog_line A ρ V hx)

end Vienna08
