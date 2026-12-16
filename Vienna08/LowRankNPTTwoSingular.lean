module
public import Vienna08.LowRankPairedCoercivity
public import Vienna08.EntropyDepolarization
public import Vienna08.LowRankFlatPPTCompact
public import Vienna08.LowRankSupportBarrier
public import Vienna08.LowRankPPTLogGap
@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped ComplexOrder Topology
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 550000

theorem lowRankNPTTwo_displacement_energy_pos
    {ρ P R D B : Operator} (hρ : ρ.PosSemidef) (hR : R.PosDef)
    (hDP : ((1-P) * D * (1-P)).PosSemidef)
    (hP : P.IsHermitian) (hD : D.IsHermitian) (ht : D.trace = 0)
    (hD₀ : D ≠ 0) (hRB : R * ρ * B = P) :
    0 < (ρ * (R * D * R * D * R)).trace.re := by
  have hn := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hρ
    (resolventHessian_psd hR.posSemidef hD))).1
  refine lt_of_le_of_ne hn ?_
  intro hz
  have hDR := resolventEnergy_zero_implies_annihilation hρ hR hD hz.symm
  have h0 : D * P = 0 := by
    rw [← hRB, ← Matrix.mul_assoc D (R * ρ) B, ← Matrix.mul_assoc D R ρ, hDR, zero_mul]
  have h1 : P * D = 0 := by
    simpa only [Matrix.conjTranspose_mul, hP.eq, hD.eq, Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose h0
  have hq : (1-P) * D * (1-P) = D := by
    rw [sub_mul, one_mul, h1, sub_zero, mul_sub, mul_one, h0, sub_zero]
  have hzero := hDP.trace_eq_zero_iff.mp (by rw [hq, ht])
  exact hD₀ (hq.symm.trans hzero)


theorem lowRankNPTTwo_displacement_kernel_uniform
    {ρ P : Operator} {k : Coord} (hρ : ρ.PosSemidef) (hP : P.IsHermitian)
    (hk : k ∈ pptPauliDomain)
    (hspan : ∀ u ∈ Icc (1/4 : ℝ) (3/8), ∃ B : Operator, lowRankResolvent k u * ρ * B = P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q in 𝓝 k, ∀ v : Coord, ‖v‖ = 1 →
      ((1-P) * chartDirection pauliBasis v * (1-P)).PosSemidef →
      ∀ u ∈ Icc (1/4 : ℝ) (3/8), c ≤ entropyCurvatureKernel ρ ((q,v),u) := by
  let U : Set ℝ := Icc (1/4 : ℝ) (3/8)
  let S : Set Coord := Metric.sphere 0 1 ∩
    {v | ((1-P) * chartDirection pauliBasis v * (1-P)).PosSemidef}
  let K := S ×ˢ U
  have hS : IsCompact S :=
    (isCompact_sphere _ _).inter_right (Matrix.posSemidef_is_closed.preimage
      ((continuous_const.mul continuous_chartDirection).mul continuous_const))
  have hK : IsCompact K := hS.prod isCompact_Icc
  let F : Coord × (Coord × ℝ) → ℝ := fun p => entropyCurvatureKernel ρ ((p.1,p.2.1),p.2.2)
  have hcont (x : Coord × ℝ) (hx : x ∈ K) : ContinuousAt F (k,x) := by
    have hR := logSegment_posDef_psd (positiveSemidefinite_iff_matrix.mp hk.1.1)
      (show 0 ≤ x.2 by linarith [hx.2.1]) (show x.2 < 1 by linarith [hx.2.2])
    have hc : ContinuousAt (entropyCurvatureKernel ρ) ((k,x.1),x.2) :=
      continuousAt_entropyCurvatureKernel ρ hR.isUnit
    have hg : Continuous (fun p : Coord × (Coord × ℝ) => ((p.1,p.2.1),p.2.2)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)
    exact hc.comp (x := (k,x)) hg.continuousAt
  by_cases he : K.Nonempty
  · have hc : ContinuousOn (fun x => F (k,x)) K := fun x hx =>
      ((hcont x hx).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn he hc
    have hx1 : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hx.1.1
    have hx0 : x.1 ≠ 0 := by intro h; simp [h] at hx1
    obtain ⟨B,hB⟩ := hspan x.2 hx.2
    have hR : (lowRankResolvent k x.2).PosDef :=
      (logSegment_posDef_psd (positiveSemidefinite_iff_matrix.mp hk.1.1)
        (by linarith [hx.2.1]) (by linarith [hx.2.2])).inv
    have hs : 0 < F (k,x) := by
      change 0 < (2*x.2) * (ρ * (lowRankResolvent k x.2 * chartDirection pauliBasis x.1 *
        lowRankResolvent k x.2 * chartDirection pauliBasis x.1 * lowRankResolvent k x.2)).trace.re
      exact mul_pos (by linarith [hx.2.1]) (lowRankNPTTwo_displacement_energy_pos
        hρ hR hx.1.2 hP (chartDirection_isHermitian _) (chartDirection_trace_zero _)
        (chartDirection_ne_zero hx0) hB)
    refine ⟨F (k,x)/2,by positivity,?_⟩
    have H : ∀ᶠ q in 𝓝 k, ∀ z ∈ K, F (k,x)/2 < F (q,z) := by
      apply hK.eventually_forall_of_forall_eventually
      intro z hz
      have hz' : F (k,x)/2 < F (k,z) := (by linarith : F (k,x)/2 < F (k,x)).trans_le (hm hz)
      exact (hcont z hz).eventually (Ioi_mem_nhds hz')
    filter_upwards [H] with q hq v hv hvP u hu
    exact (hq (v,u) ⟨⟨by simpa [Metric.mem_sphere,dist_zero_right] using hv,hvP⟩,hu⟩).le
  · refine ⟨1,by norm_num,Filter.Eventually.of_forall ?_⟩
    intro q v hv hvP u hu
    exact (he ⟨(v,u),⟨⟨by simpa [Metric.mem_sphere,dist_zero_right] using hv,hvP⟩,hu⟩⟩).elim

theorem lowRankNPTTwo_displacement_curvature_uniform
    {ρ P : Operator} {k : Coord} (hρ : ρ.PosSemidef) (hP : P.IsHermitian)
    (hk : k ∈ pptPauliDomain)
    (hspan : ∀ u ∈ Icc (1/4 : ℝ) (3/8), ∃ B : Operator, lowRankResolvent k u * ρ * B = P) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ q in 𝓝 k, q ∈ strictDomain pauliBasis →
      ∀ v : Coord, ((1-P) * chartDirection pauliBasis v * (1-P)).PosSemidef →
        μ * ‖v‖^2 ≤ traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) := by
  obtain ⟨c,hc,H⟩ := lowRankNPTTwo_displacement_kernel_uniform hρ hP hk hspan
  refine ⟨c/8,by positivity,?_⟩
  have hn (q : Coord) (hq : q ∈ strictDomain pauliBasis) (v : Coord) (hv : ‖v‖ = 1)
      (hvP : ((1-P) * chartDirection pauliBasis v * (1-P)).PosSemidef)
      (hqU : ∀ v : Coord, ‖v‖ = 1 → ((1-P) * chartDirection pauliBasis v * (1-P)).PosSemidef →
        ∀ u ∈ Icc (1/4 : ℝ) (3/8), c ≤ entropyCurvatureKernel ρ ((q,v),u)) :
      c/8 ≤ traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) := by
    let k := fun u : ℝ => entropyCurvatureKernel ρ ((q,v),u)
    have hA := positiveDefinite_iff_matrix.mp hq.1
    have hK : ContinuousOn k (Icc 0 1) := by
      intro u hu
      have hp := (logSegment_posDef hA hu).isUnit
      have hp' : Continuous (fun x : ℝ => ((q,v),x)) := continuous_const.prodMk continuous_id
      exact ((continuousAt_entropyCurvatureKernel ρ hp).comp hp'.continuousAt).continuousWithinAt
    have hI : IntervalIntegrable k volume 0 1 := by
      apply hK.intervalIntegrable_of_Icc
      norm_num
    have hnon (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ k u := by
      let R := (logSegment (affineState pauliBasis q) u)⁻¹
      let V := chartDirection pauliBasis v
      have hp := trace_mul_psd_nonneg hρ
        (resolventHessian_psd (logSegment_posDef hA hu).inv.posSemidef (chartDirection_isHermitian v))
      exact mul_nonneg (by linarith [hu.1]) (Complex.nonneg_iff.mp hp).1
    have hle : (∫ u in (1/4 : ℝ)..(3/8), k u) ≤ ∫ u in (0 : ℝ)..1, k u :=
      intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hnon u ⟨hu.1.le,hu.2⟩) hI
    have hsub : IntervalIntegrable k volume (1/4 : ℝ) (3/8) :=
      hI.mono_set (by
        rw [uIcc_of_le (by norm_num : (1/4 : ℝ) ≤ 3/8),uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Icc_subset_Icc (by norm_num) (by norm_num))
    have hc' : (∫ _ in (1/4 : ℝ)..(3/8), c) ≤ ∫ u in (1/4 : ℝ)..(3/8), k u :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hsub
        (fun u hu => hqU v hv hvP u hu)
    have he : (∫ _ in (1/4 : ℝ)..(3/8), c) = c/8 := by
      rw [intervalIntegral.integral_const]
      ring
    rw [he] at hc'
    exact hc'.trans hle
  filter_upwards [H] with q hqU hq v hvP
  by_cases hv : v = 0
  · simp only [hv, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact traceLogCurvature_nonneg hρ (positiveDefinite_iff_matrix.mp hq.1)
      (chartDirection_isHermitian _)
  let w := ‖v‖⁻¹ • v
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have he : ‖v‖ • w = v := by
    simp only [w, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hwP : ((1-P) * chartDirection pauliBasis w * (1-P)).PosSemidef := by
    dsimp [w]
    rw [chartDirection_smul_real, Matrix.mul_smul, Matrix.smul_mul]
    exact hvP.smul (inv_nonneg.mpr hp.le)
  have h := hn q hq w hw hwP hqU
  have hs : traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) =
      (‖v‖*‖v‖) * traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis w) := by
    conv_lhs => rw [← he, chartDirection_smul_real, traceLogCurvature_direction_smul]
  rw [hs, pow_two, mul_comm (c/8)]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hp.le)

#print axioms lowRankNPTTwo_displacement_curvature_uniform

#print axioms lowRankNPTTwo_displacement_kernel_uniform

#print axioms lowRankNPTTwo_displacement_energy_pos
theorem lowRankNPTTwo_strict_segment_of_boundary {k x : Coord}
    (hk : k ∈ pptPauliDomain) (hx : x ∈ strictDomain pauliBasis)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    coordinateSegment k x s ∈ strictDomain pauliBasis := by
  rw [← strictPauliDomain_open.interior_eq]
  apply (strictDomain_convex pauliBasis).combo_closure_interior_mem_interior
  · rwa [closure_strictPauliDomain]
  · rwa [strictPauliDomain_open.interior_eq]
  · linarith
  · exact hs
  · ring

theorem lowRankNPTTwo_entropy_upper_on_segment {ρ : Operator} {k x : Coord} {L : ℝ}
    (hρ : ρ.PosSemidef) (hk : k ∈ pptPauliDomain) (hx : x ∈ strictDomain pauliBasis)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    entropyObjective ρ (coordinateSegment k x s) ≤ (1-s)*L + s*entropyObjective ρ x := by
  let k' : ℝ → Coord := fun t => (1-t) • k
  have hk' : Tendsto k' (𝓝[>] (0 : ℝ)) (𝓝 k) := by
    have hc : Continuous k' := (continuous_const.sub continuous_id).smul continuous_const
    have ht : Tendsto k' (𝓝[>] (0 : ℝ)) (𝓝 (k' 0)) :=
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [k'] using ht
  have hnorm : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), k' t ∈ strictDomain pauliBasis := by
    have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hl : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hp,hl] with t ht ht'
    change positiveDefinite (affineState pauliBasis ((1 - t) • k)) ∧
      positiveDefinite (partialTranspose (affineState pauliBasis ((1 - t) • k)))
    rw [affineState_smul_withCenter]
    exact (mixWithCenter_strictPPT hk ht ht'.le).2
  have hc : Continuous (fun q => coordinateSegment q x s) := by
    unfold coordinateSegment
    exact ((continuous_const (y := 1-s)).smul continuous_id).add continuous_const
  have hst := lowRankNPTTwo_strict_segment_of_boundary hk hx hs hs'
  have hcEnt := (entropyObjective_continuousOn_of_positive (ρ := ρ)
    (D := strictDomain pauliBasis) (fun _ h => h.1)) _
      hst |>.continuousAt (strictPauliDomain_open.mem_nhds hst)
  apply le_of_tendsto_of_tendsto (hcEnt.tendsto.comp (hc.continuousAt.tendsto.comp hk'))
    (((tendsto_entropy_of_finite_extended hρ hk hL).const_mul (1-s)).add_const (s*entropyObjective ρ x))
  filter_upwards [hnorm] with t ht
  exact (entropyObjective_convex hρ).2 ht hx (by linarith) hs.le (by ring)

#print axioms lowRankNPTTwo_entropy_upper_on_segment

theorem lowRankNPTTwo_scalar_quadratic_gap
    {g : ℝ → ℝ} {a b c L U : ℝ} (hab : a ≤ b)
    (hg : DifferentiableOn ℝ g (Icc a b))
    (hg' : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x)
    (hg'' : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv g) x)
    (hcurv : ∀ x ∈ Ioo a b, c ≤ deriv (deriv g) x)
    (hmin : L ≤ g ((a+b)/2)) (ha : g a ≤ U) (hb : g b ≤ U) :
    c * (b-a)^2 / 8 ≤ U-L := by
  let p := fun x : ℝ => c/2*x^2
  have hp (x : ℝ) : HasDerivAt p (c*x) x := by
    have h := ((hasDerivAt_id x).pow 2).const_mul (c/2)
    convert h using 1 <;> simp [p] <;> ring
  let f := fun x => g x - p x
  have hder (x : ℝ) (hx : x ∈ Ioo a b) : deriv f x = deriv g x - c*x :=
    ((hg' x hx).hasDerivAt.sub (hp x)).deriv
  have hder' (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (deriv f) (deriv (deriv g) x - c) x := by
    have hcx : HasDerivAt (fun t : ℝ => c*t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    apply ((hg'' x hx).hasDerivAt.sub hcx).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact hder z hz
  have hf : ConvexOn ℝ (Icc a b) f := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
      (hg.continuousOn.sub (fun x _ => (hp x).continuousAt.continuousWithinAt))
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hg' x hx).sub (hp x).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hder' x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      change 0 ≤ deriv (deriv f) x
      rw [(hder' x hx).deriv]
      exact sub_nonneg.mpr (hcurv x hx)
  have h := hf.2 (show a ∈ Icc a b from ⟨le_rfl,hab⟩) (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2*a+1/2*b = (a+b)/2 by ring] at h
  dsimp [f,p] at h
  linarith only [h,hmin,ha,hb]

#print axioms lowRankNPTTwo_scalar_quadratic_gap


theorem lowRankNPTTwo_singular_norm_gap
    {ρ P : Operator} {k : Coord} {L : ℝ} (hρ : ρ.PosSemidef) (hP : P.IsHermitian)
    (hk : k ∈ pptPauliDomain)
    (hAP : affineState pauliBasis k * (1-P) = 0)
    (hspan : ∀ u ∈ Icc (1/4 : ℝ) (3/8), ∃ B : Operator, lowRankResolvent k u * ρ * B = P)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ strictDomain pauliBasis,
      C * ‖r-k‖^2 ≤ entropyObjective ρ r - L := by
  obtain ⟨μ,hμ,H⟩ := lowRankNPTTwo_displacement_curvature_uniform hρ hP hk hspan
  set S : Set Coord := {q | q ∈ strictDomain pauliBasis →
      ∀ v : Coord, ((1-P) * chartDirection pauliBasis v * (1-P)).PosSemidef →
        μ * ‖v‖^2 ≤ traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v)}
  have Hus : ∀ᶠ s : ℝ in 𝓝 0, ∀ r ∈ pptPauliDomain, coordinateSegment k r s ∈ S := by
    apply pptPauliDomain_compact.eventually_forall_of_forall_eventually
    intro r hr
    have hc : Continuous (fun z : ℝ × Coord => coordinateSegment k z.2 z.1) := by
      unfold coordinateSegment
      exact (((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul continuous_snd))
    have he : coordinateSegment k r 0 = k := by simp [coordinateSegment]
    have ht := (hc.continuousAt (x := (0,r))).tendsto
    change Tendsto _ _ (𝓝 (coordinateSegment k r 0)) at ht
    rw [he] at ht
    exact ht.eventually H
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp Hus
  let b := min (e/2) (1/2)
  have hb : 0 < b := lt_min (by positivity) (by norm_num)
  have hb1 : b ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hbe : b < e := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨μ*b^2/32,by positivity,?_⟩
  intro r hr
  have hr' : r ∈ pptPauliDomain := by rw [← closure_strictPauliDomain]; exact subset_closure hr
  let A := affineState pauliBasis k
  let V := affineState pauliBasis r - A
  let P' := coordinateSegment k r
  let F := fun t => entropyObjective ρ (P' t)
  have hP' : Continuous P' := continuous_coordinateSegment k r
  have hchart : chartDirection pauliBasis (r-k) = V := by
    have hm := affineState_add_direction pauliBasis k (r-k) 1
    rw [show k+(1:ℝ) • (r-k) = r by rw [one_smul]; abel, one_smul] at hm
    exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hm.symm)
  have hV : ((1-P)*V*(1-P)).PosSemidef := by
    dsimp only [V,A]
    let Q := (1:Operator)-P
    change (Q*(affineState pauliBasis r - affineState pauliBasis k)*Q).PosSemidef
    have hAQ : affineState pauliBasis k * Q = 0 := hAP
    rw [Matrix.mul_sub Q,Matrix.sub_mul _ _ Q,Matrix.mul_assoc Q (affineState pauliBasis k),hAQ,mul_zero,sub_zero]
    have hrA : (affineState pauliBasis r).PosSemidef := (positiveDefinite_iff_matrix.mp hr.1).posSemidef
    have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
    have hQr := hrA.conjTranspose_mul_mul_same Q
    rw [hQ.eq] at hQr
    exact hQr
  have hmem (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :=
    lowRankNPTTwo_strict_segment_of_boundary hk hr ht.1 ht.2
  have derivs (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ (deriv F) t ∧
        deriv (deriv F) t = traceLogCurvature ρ (affineState pauliBasis (P' t)) V := by
    let M := affineState pauliBasis (P' t)
    have hp : M.PosDef := positiveDefinite_iff_matrix.mp (hmem t ht).1
    have hneigh : ∀ᶠ s : ℝ in 𝓝 0, (M + s • V).PosDef := by
      have hoc := strictPauliDomain_open.mem_nhds (hmem t ht)
      have hct : ContinuousAt (fun s : ℝ => P' (t + s)) 0 :=
        hP'.continuousAt.comp (continuous_const.add continuous_id).continuousAt
      have hct' : Tendsto (fun s : ℝ => P' (t + s)) (𝓝 0) (𝓝 (P' t)) := by
        simpa only [add_zero] using hct.tendsto
      filter_upwards [hct' hoc] with s hs
      have h := positiveDefinite_iff_matrix.mp hs.1
      have hEq : affineState pauliBasis (P' (t + s)) = M + s • V := by
        change affineState pauliBasis (coordinateSegment k r (t+s)) =
          affineState pauliBasis (coordinateSegment k r t) + s • V
        rw [affineState_coordinateSegment, affineState_coordinateSegment, add_smul, add_assoc]
      rwa [hEq] at h
    let G := fun s : ℝ => -traceLog ρ (M + s • V)
    have he : G = fun s => F (t + s) := by
      funext s
      change -traceLog ρ (M + s • V) = -traceLog ρ (affineState pauliBasis (P' (t+s)))
      apply congrArg (fun Z => -traceLog ρ Z)
      change affineState pauliBasis (coordinateSegment k r t) + s • V =
        affineState pauliBasis (coordinateSegment k r (t+s))
      rw [affineState_coordinateSegment, affineState_coordinateSegment, add_smul, add_assoc]
    have h₁ := (hasDerivAt_traceLog hp ρ V).neg.differentiableAt
    change DifferentiableAt ℝ G 0 at h₁
    have h₂ := (hasDerivAt_deriv_negTraceLog_line (ρ := ρ) hp hneigh)
    change HasDerivAt (deriv G) _ 0 at h₂
    have hd := h₂.deriv
    have hl : (fun s : ℝ => F (t + s)) ∘ (fun s : ℝ => s - t) = F := by
      ext s
      dsimp [Function.comp_def]
      congr 1
      ring
    have hl' : (fun s : ℝ => deriv F (t + s)) ∘ (fun s : ℝ => s - t) = deriv F := by
      ext s
      dsimp [Function.comp_def]
      congr 1
      ring
    have ht0 : t - t = 0 := sub_self t
    have hsub : DifferentiableAt ℝ (fun s : ℝ => s - t) t :=
      differentiableAt_id.sub_const t
    rw [he, ← ht0] at h₁
    have hd₁ := h₁.comp (f := fun s : ℝ => s - t) t hsub
    rw [hl] at hd₁
    have hd₂ := h₂.differentiableAt
    rw [he, show deriv (fun s : ℝ => F (t+s)) = fun s => deriv F (t+s) from
      funext (fun s => deriv_comp_const_add F t s), ← ht0] at hd₂
    have hd₂' := hd₂.comp (f := fun s : ℝ => s - t) t hsub
    rw [hl'] at hd₂'
    refine ⟨hd₁, hd₂', ?_⟩
    change deriv (deriv G) 0 = _ at hd
    rw [he, show deriv (fun s : ℝ => F (t+s)) = fun s => deriv F (t+s) from
      funext (fun s => deriv_comp_const_add F t s), deriv_comp_const_add, add_zero] at hd
    exact hd

  have hI (s : ℝ) (hs : s ∈ Icc (b/2) b) : s ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_of_lt_of_le (by positivity : 0 < b/2) hs.1,hs.2.trans hb1⟩
  have hcurv (s : ℝ) (hs : s ∈ Ioo (b/2) b) : μ*‖r-k‖^2 ≤ deriv (deriv F) s := by
    have hs' := hI s ⟨hs.1.le,hs.2.le⟩
    have hsball : s ∈ Metric.ball 0 e := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs'.1]
      exact hs.2.trans hbe
    rw [(derivs s hs').2.2, ← hchart]
    exact hball hsball r hr' (hmem s hs') (r-k) (hchart ▸ hV)
  have hobj : L ≤ entropyObjective ρ r := by
    have hh : extendedEntropyObjective ρ k ≤ extendedEntropyObjective ρ r := hmin hr'
    rw [hL,extendedEntropyObjective_strict hρ hr.1] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have Htop (s : ℝ) (hs : s ∈ Icc (b/2) b) : F s ≤ entropyObjective ρ r := by
    have hs' := hI s hs
    exact (lowRankNPTTwo_entropy_upper_on_segment hρ hk hr hL hs'.1 hs'.2).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hobj (sub_nonneg.mpr hs'.2)])
  have Hmid : L ≤ F ((b/2+b)/2) := by
    have hs := hI ((b/2+b)/2) (by constructor <;> linarith : (b/2+b)/2 ∈ Icc (b/2) b)
    have hh : extendedEntropyObjective ρ k ≤ extendedEntropyObjective ρ (coordinateSegment k r ((b/2+b)/2)) :=
      hmin (show P' ((b/2+b)/2) ∈ pptPauliDomain from by
      rw [← closure_strictPauliDomain]; exact subset_closure (hmem _ hs))
    rw [hL,extendedEntropyObjective_strict hρ (hmem _ hs).1] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have hgap := lowRankNPTTwo_scalar_quadratic_gap (show b/2 ≤ b by linarith)
    (fun s hs => (derivs s (hI s hs)).1.differentiableWithinAt)
    (fun s hs => (derivs s (hI s ⟨hs.1.le,hs.2.le⟩)).1)
    (fun s hs => (derivs s (hI s ⟨hs.1.le,hs.2.le⟩)).2.1) hcurv Hmid
    (Htop (b/2) ⟨le_rfl,by linarith⟩) (Htop b ⟨by linarith,le_rfl⟩)
  have heq : μ*b^2/32*‖r-k‖^2 = (μ*‖r-k‖^2)*(b-b/2)^2/8 := by ring
  rw [heq]; exact hgap

#print axioms lowRankNPTTwo_singular_norm_gap


theorem lowRankNPTTwo_resolvent_support_witness {ρ A P B : Operator}
    (hA : A.PosSemidef) (hP : P.IsHermitian)
    (hAP : A*(1-P)=0) (hB : ρ*B=P)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    ∃ C : Operator, (logSegment A u)⁻¹ * ρ * C = P := by
  let T := logSegment A u
  have huT := (Matrix.isUnit_iff_isUnit_det _).mp (logSegment_posDef_psd hA hu hu').isUnit
  have hPA : P*A = A := by
    have hA' : A*P = A := by
      have h := hAP
      rw [mul_sub,mul_one,sub_eq_zero] at h
      exact h.symm
    simpa only [Matrix.conjTranspose_mul,hP.eq,hA.isHermitian.eq] using
      congrArg Matrix.conjTranspose hA'
  have hA' : A*P = A := by
    have h := hAP
    rw [mul_sub,mul_one,sub_eq_zero] at h
    exact h.symm
  have hcomm : P*T = T*P := by
    simp only [T,logSegment,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
      mul_one,one_mul,hPA,hA']
  refine ⟨B*T,?_⟩
  rw [Matrix.mul_assoc,← Matrix.mul_assoc ρ B T,hB,hcomm,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ huT,one_mul]

theorem lowRankNPTTwo_leakage_square {ρ P : Operator} {k : Coord} {L : ℝ}
    (hρ : ρ.PosSemidef) (hP : P.IsHermitian) (hk : k ∈ pptPauliDomain)
    (hAP : affineState pauliBasis k * (1-P) = 0)
    (hB : ∃ B : Operator, ρ * B = P)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ initialTiltBall, ∀ t > (0 : ℝ),
      (((1-P) * affineState pauliBasis (inverseTiltedPath hρ y t)).trace.re)^2 ≤ C/t := by
  obtain ⟨B,hB⟩ := hB
  have hspan (u : ℝ) (hu : u ∈ Icc (1/4 : ℝ) (3/8)) :
      ∃ B : Operator, lowRankResolvent k u * ρ * B = P :=
    lowRankNPTTwo_resolvent_support_witness (positiveSemidefinite_iff_matrix.mp hk.1.1)
      hP hAP hB (by linarith [hu.1]) (by linarith [hu.2])
  obtain ⟨c,hc,hc'⟩ := lowRankNPTTwo_singular_norm_gap hρ hP hk hAP hspan hL hmin
  let Δ : Coord →L[ℝ] Operator := ({
    toFun := chartDirection pauliBasis
    map_add' := chartDirection_add_real
    map_smul' := chartDirection_smul_real } : Coord →ₗ[ℝ] Operator).toContinuousLinearMap
  let T := (tracePairingCLM (1-P)).comp Δ
  refine ⟨248*(‖T‖^2+1)/c,by positivity,?_⟩
  intro y hy t ht
  let r := inverseTiltedPath hρ y t
  have hr := (inverseTiltedPath_min hρ y t ht.le).1
  have hchart : chartDirection pauliBasis (r-k) = affineState pauliBasis r - affineState pauliBasis k := by
    have hm := affineState_add_direction pauliBasis k (r-k) 1
    rw [show k+(1:ℝ) • (r-k) = r by rw [one_smul]; abel,one_smul] at hm
    exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hm.symm)
  have hPA : (1-P) * affineState pauliBasis k = 0 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      hP.eq,(hermitian_iff_matrix.mp (affinePauli_hermitian k)).eq,Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hAP
  have hs : T (r-k) = (((1-P) * affineState pauliBasis r).trace.re) := by
    change ((1-P) * chartDirection pauliBasis (r-k)).trace.re = _
    rw [hchart,Matrix.mul_sub,hPA,sub_zero]
  have hn := T.le_opNorm (r-k)
  rw [hs,Real.norm_eq_abs] at hn
  have hg := (hc' r hr).trans (inverseTiltedPath_gap_uniform hρ hk hL ht hy)
  have hbound : ‖r-k‖^2 ≤ (248/t)/c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hg)
  calc
    _ ≤ ‖T‖^2 * ‖r-k‖^2 := by
      rw [← mul_pow, ← sq_abs ((1-P)*affineState pauliBasis r).trace.re]
      exact pow_le_pow_left₀ (abs_nonneg _) hn 2
    _ ≤ (‖T‖^2+1) * ‖r-k‖^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ (‖T‖^2+1) * ((248/t)/c) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

#print axioms lowRankNPTTwo_leakage_square

theorem lowRankNPTTwo_hessian_majorizes_terms {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) {t : ℝ} (ht : 0 ≤ t) (v : Coord) :
    t * traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) ≤
      dot (tiltedHessianCLM ρ t q v) v ∧
    traceLogCurvature 1 (affineState pauliBasis q) (chartDirection pauliBasis v) ≤
      dot (tiltedHessianCLM ρ t q v) v := by
  rw [coe_tiltedHessianCLM ρ t hq, ← tiltedSecondDirectional_eq_dot_hessian ρ t hq]
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hT : (partialTranspose A).PosDef := positiveDefinite_iff_matrix.mp hq.2
  have hV : V.IsHermitian := chartDirection_isHermitian v
  have hTV : (partialTranspose V).IsHermitian :=
    hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian (hermitian_iff_matrix.mpr hV))
  have hbar₁ := traceLogCurvature_nonneg Matrix.PosSemidef.one hA hV
  have hbar₂ := traceLogCurvature_nonneg Matrix.PosSemidef.one hT hTV
  have hcurv := mul_nonneg ht (traceLogCurvature_nonneg hρ hA hV)
  change _ ≤ -(dLogMixedMatrix A V V).trace.re -
    (dLogMixedMatrix (partialTranspose A) (partialTranspose V) (partialTranspose V)).trace.re -
    t * (ρ * dLogMixedMatrix A V V).trace.re ∧
    _ ≤ -(dLogMixedMatrix A V V).trace.re -
    (dLogMixedMatrix (partialTranspose A) (partialTranspose V) (partialTranspose V)).trace.re -
    t * (ρ * dLogMixedMatrix A V V).trace.re
  rw [dLogMixedMatrix_diag, dLogMixedMatrix_diag]
  have h₁ := trace_dLogCurvature_eq_neg hA (1 : Operator) V
  have h₂ := trace_dLogCurvature_eq_neg hT (1 : Operator) (partialTranspose V)
  rw [one_mul] at h₁ h₂
  rw [h₁, h₂, trace_dLogCurvature_eq_neg hA]
  constructor <;> linarith only [hbar₁,hbar₂,hcurv]

theorem lowRankNPTTwo_singular_tail_coercivity_eventually
    {ρ P : Operator} {k : Coord} {L : ℝ} (hρ : ρ.PosSemidef) (hP : P.IsHermitian)
    (hPP : P*P=P) (hk : k ∈ pptPauliDomain)
    (hAP : affineState pauliBasis k * (1-P) = 0)
    (hB : ∃ B : Operator, ρ*B=P)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k) :
    ∃ μ T : ℝ, 0 < μ ∧ 1 ≤ T ∧ ∀ y ∈ initialTiltBall, ∀ t ≥ T,
      ∀ v : Coord, ‖v‖ = 1 →
      μ * t ≤ dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t) v) v := by
  obtain ⟨C,hC,hleak⟩ := lowRankNPTTwo_leakage_square hρ hP hk hAP hB hL hmin
  obtain ⟨B₀,hB₀⟩ := hB
  have hspan (u : ℝ) (hu : u ∈ Icc (1/4 : ℝ) (1/2)) :
      ∃ B : Operator, lowRankResolvent k u * ρ * B = P :=
    lowRankNPTTwo_resolvent_support_witness (positiveSemidefinite_iff_matrix.mp hk.1.1)
      hP hAP hB₀ (by linarith [hu.1]) (by linarith [hu.2])
  obtain ⟨c₀,hc₀,hgap⟩ := lowRankNPTTwo_singular_norm_gap hρ hP hk hAP
    (fun u hu => hspan u ⟨hu.1,hu.2.trans (by norm_num)⟩) hL hmin
  let Q : Operator := 1-P
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hQQ : Q*Q=Q := by
    dsimp [Q]
    simp only [sub_mul, mul_sub, mul_one, one_mul, hPP]
    abel
  have hQpsd : Q.PosSemidef := by
    simpa only [hQ.eq,hQQ] using Matrix.posSemidef_conjTranspose_mul_self Q
  let H := fun (y : Coord) (t : ℝ) (v : Coord) =>
    dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t) v) v
  change ∃ μ T : ℝ, 0 < μ ∧ 1 ≤ T ∧ ∀ y ∈ initialTiltBall, ∀ t ≥ T,
        ∀ v : Coord, ‖v‖ = 1 → μ * t ≤ H y t v
  by_contra! h
  have hn (n : ℕ) : ∃ y ∈ initialTiltBall, ∃ t ≥ ((n : ℝ)+1), ∃ v : Coord,
      ‖v‖ = 1 ∧ H y t v < t / ((n : ℝ)+1) := by
    have ha : 0 < (n : ℝ)+1 := by positivity
    obtain ⟨y,hy,t,ht,v,hv,hh⟩ := h (((n : ℝ)+1)⁻¹) ((n : ℝ)+1)
      (inv_pos.mpr ha) (le_add_of_nonneg_left (Nat.cast_nonneg n))
    exact ⟨y,hy,t,ht,v,hv,by simpa only [div_eq_mul_inv,mul_comm t] using hh⟩
  choose y hy t ht v hv hh using hn
  have ht₁ (n : ℕ) : 1 ≤ t n := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg n)) (ht n)
  have ht₀ (n : ℕ) : 0 < t n := zero_lt_one.trans_le (ht₁ n)
  let q := fun n => inverseTiltedPath hρ (y n) (t n)
  have hq (n : ℕ) : q n ∈ strictDomain pauliBasis :=
    (inverseTiltedPath_min hρ (y n) (t n) (ht₀ n).le).1
  have hqP (n : ℕ) : q n ∈ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure (hq n)
  choose u hu hE using fun n => lowRank_exists_small_kernel hρ (hq n) (v n)
  let K := (pptPauliDomain ×ˢ Metric.sphere (0 : Coord) 1) ×ˢ Icc (1/4 : ℝ) (1/2)
  have hK : IsCompact K := (pptPauliDomain_compact.prod (isCompact_sphere _ _)).prod isCompact_Icc
  let z := fun n => ((q n,v n),u n)
  have hz (n : ℕ) : z n ∈ K := ⟨⟨hqP n,by simpa [Metric.mem_sphere,dist_zero_right] using hv n⟩,hu n⟩
  obtain ⟨⟨⟨a,b⟩,c⟩,hK0,φ,hφ,hzφ⟩ := hK.tendsto_subseq hz
  have ha : a ∈ pptPauliDomain := hK0.1.1
  have hc : c ∈ Icc (1/4 : ℝ) (1/2) := hK0.2
  have hb : b ≠ 0 := by
    have hh : ‖b‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hK0.1.2
    exact fun hz => by simp [hz] at hh
  have hzφ' : Tendsto (fun n => ((q (φ n), v (φ n)),u (φ n))) atTop (𝓝 ((a,b),c)) := hzφ
  have hcq : Continuous (fun p : (Coord × Coord) × ℝ => p.1.1) :=
    continuous_fst.comp continuous_fst
  have hcv : Continuous (fun p : (Coord × Coord) × ℝ => p.1.2) :=
    continuous_snd.comp continuous_fst
  have hLimq : Tendsto (fun n => q (φ n)) atTop (𝓝 a) := hcq.continuousAt.tendsto.comp hzφ'
  have hLimv : Tendsto (fun n => v (φ n)) atTop (𝓝 b) := hcv.continuousAt.tendsto.comp hzφ'

  have hN : Tendsto (fun n => (φ n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (show Tendsto (fun n => (φ n : ℝ)) atTop atTop from
        tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hCd (n : ℕ) : ‖q (φ n) - k‖^2 ≤ (248/c₀)/((φ n : ℝ)+1) := by
    have hg := (hgap _ (hq (φ n))).trans (inverseTiltedPath_gap_uniform hρ hk hL (ht₀ _) (hy _))
    have hp : ‖q (φ n)-k‖^2 ≤ (248/t (φ n))/c₀ :=
      (le_div_iff₀ hc₀).mpr (by simpa only [mul_comm] using hg)
    exact hp.trans (by calc
        248/t (φ n)/c₀ ≤ (248/((φ n : ℝ)+1))/c₀ :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) (ht _)) hc₀.le
        _ = _ := by ring)
  have hEq : a = k := by
    have HD : Tendsto (fun n => ‖q (φ n)-k‖^2) atTop (𝓝 (‖a-k‖^2)) :=
      ((hLimq.sub_const k).norm).pow 2
    have h := le_of_tendsto_of_tendsto' HD (hN.const_div_atTop (248/c₀)) hCd
    have hf : ‖a-k‖ = 0 := by
      by_contra hneq
      exact (not_lt_of_ge h) (sq_pos_of_ne_zero hneq)
    exact sub_eq_zero.mp (norm_eq_zero.mp hf)
  subst a
  have hX (n : ℕ) := lowRankNPTTwo_hessian_majorizes_terms hρ (hq n) (ht₀ n).le (v n)
  have hLimE := (continuousAt_entropyCurvatureKernel ρ (q := k) (v := b) (u := c)
    (logSegment_posDef_psd (positiveSemidefinite_iff_matrix.mp hk.1.1)
      (by linarith [hc.1]) (by linarith [hc.2])).isUnit).tendsto.comp hzφ'
  have hposKernel (n : ℕ) : 0 ≤ entropyCurvatureKernel ρ ((q (φ n),v (φ n)),u (φ n)) := by
    have hi := hu (φ n)
    have hR := (logSegment_posDef (positiveDefinite_iff_matrix.mp (hq (φ n)).1)
      (show u (φ n) ∈ Icc (0:ℝ) 1 from ⟨by linarith [hi.1],by linarith [hi.2]⟩)).inv
    exact mul_nonneg (by linarith [hi.1]) ((Complex.nonneg_iff.mp
      (trace_mul_psd_nonneg hρ (resolventHessian_psd hR.posSemidef
        (chartDirection_isHermitian (v (φ n)))))).1)
  have hzero : entropyCurvatureKernel ρ ((k,b),c) = 0 := by
    apply le_antisymm _ (ge_of_tendsto' hLimE hposKernel)
    apply le_of_tendsto_of_tendsto' hLimE (hN.const_div_atTop 4)
    intro n
    have hsmall : t (φ n) * _ ≤ H (y (φ n)) (t (φ n)) (v (φ n)) := (hX (φ n)).1
    have hc' : traceLogCurvature ρ (affineState pauliBasis (q (φ n)))
        (chartDirection pauliBasis (v (φ n))) ≤ 1/((φ n : ℝ)+1) := by
      apply le_of_mul_le_mul_left _ (ht₀ (φ n))
      simpa only [mul_one_div] using hsmall.trans (hh (φ n)).le
    exact (hE (φ n)).trans ((mul_le_mul_of_nonneg_left hc' (by norm_num)).trans_eq (by ring))
  let R := lowRankResolvent k c
  let V := chartDirection pauliBasis b
  have hR : R.PosDef := (logSegment_posDef_psd (positiveSemidefinite_iff_matrix.mp hk.1.1)
    (by linarith [hc.1]) (by linarith [hc.2])).inv
  have hzero' : (ρ*(R*V*R*V*R)).trace.re = 0 := by
    change (2*c)*(ρ*(R*V*R*V*R)).trace.re = 0 at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by linarith [hc.1])
  obtain ⟨W,hW⟩ := hspan c hc
  have he := resolventEnergy_zero_implies_annihilation hρ hR (chartDirection_isHermitian b) hzero'
  have hVP : V*P=0 := by
    rw [← hW, ← Matrix.mul_assoc V (R*ρ) W, ← Matrix.mul_assoc V R ρ, he, zero_mul]
  have hPV : P*V=0 := by
    have hVh : V.IsHermitian := chartDirection_isHermitian b
    simpa only [Matrix.conjTranspose_mul,hP.eq,hVh.eq,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hVP
  have hQV : Q*V=V := by dsimp [Q]; rw [sub_mul,one_mul,hPV,sub_zero]
  obtain ⟨B,hB,hQB,hBV⟩ := lowRank_trace_psd_test_detect hQ hQQ
    (chartDirection_isHermitian b) hQV (chartDirection_trace_zero _) (chartDirection_ne_zero hb)
  let d := fun v : Coord => (B * chartDirection pauliBasis v).trace.re ^ 2
  have hDC : Continuous d :=
    (Complex.continuous_re.comp (continuous_const.mul continuous_chartDirection).matrix_trace).pow 2
  have hd' (n : ℕ) : d (v (φ n)) ≤ C/((φ n : ℝ)+1) := by
    let m := φ n
    let A := affineState pauliBasis (q m)
    let V := chartDirection pauliBasis (v m)
    have hA := positiveDefinite_iff_matrix.mp (hq m).1
    have hBA : (B*A).trace.re ≤ (Q*A).trace.re := by
      have h := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hQB hA.posSemidef)).1
      rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re] at h
      linarith
    have hnon := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hB hA.posSemidef)).1
    have hsquare := (pow_le_pow_left₀ hnon hBA 2).trans (hleak (y m) (hy m) (t m) (ht₀ m))
    have hbar : traceLogCurvature 1 A V ≤ H (y m) (t m) (v m) := (hX m).2
    have hbar₀ := traceLogCurvature_nonneg Matrix.PosSemidef.one hA (chartDirection_isHermitian (v m))
    calc
      _ ≤ (B*A).trace.re^2 * traceLogCurvature 1 A V :=
        lowRank_supportVector_barrier hA (chartDirection_isHermitian _) hB
      _ ≤ C / t m * traceLogCurvature 1 A V := mul_le_mul_of_nonneg_right hsquare hbar₀
      _ ≤ C / t m * (t m / ((m : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (hbar.trans (hh m).le) (div_nonneg hC.le (ht₀ m).le)
      _ = C/((φ n : ℝ)+1) := by dsimp [m]; field_simp [(ht₀ (φ n)).ne']
  have hLim := hDC.continuousAt.tendsto.comp hLimv
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto' hLim (hN.const_div_atTop C) hd')) (sq_pos_of_pos hBV)

#print axioms lowRankNPTTwo_singular_tail_coercivity_eventually

theorem lowRankNPTTwo_singular_tail_coercivity
    {ρ P : Operator} {k : Coord} {L : ℝ} (hρ : ρ.PosSemidef) (hP : P.IsHermitian)
    (hPP : P*P=P) (hk : k ∈ pptPauliDomain)
    (hAP : affineState pauliBasis k * (1-P) = 0)
    (hB : ∃ B : Operator, ρ*B=P)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ y ∈ initialTiltBall, ∀ t ≥ (1 : ℝ), ∀ v : Coord,
      μ * t * ‖v‖^2 ≤ dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t) v) v := by
  obtain ⟨μ,T,hμ,hT,H⟩ := lowRankNPTTwo_singular_tail_coercivity_eventually hρ hP hPP hk hAP hB hL hmin
  obtain ⟨a,ha,Ha⟩ := tiltedHessian_barrier_uniform_coercive hρ
  let k := min μ (a/T)
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hk : 0 < k := lt_min hμ (div_pos ha hTp)
  refine ⟨k,hk,?_⟩
  intro y hy t ht v
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  let M := tiltedHessianCLM ρ t (inverseTiltedPath hρ y t)
  change _ ≤ dot (M v) v
  by_cases hv : v = 0
  · simp [hv,dot]
  let w := ‖v‖⁻¹ • v
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have he : ‖v‖ • w = v := by
    simp only [w, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hl : k * t ≤ dot (M w) w := by
    by_cases hb : T ≤ t
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ht0).trans (H y hy t hb w hw)
    · have hq := (inverseTiltedPath_min hρ y t ht0).1
      have ha' := Ha t ht0 _ hq w
      rw [hw, one_pow, mul_one] at ha'
      have hkT : k * T ≤ a := (le_div_iff₀ hTp).1 (min_le_right _ _)
      exact ((mul_le_mul_of_nonneg_left (le_of_not_ge hb) hk.le).trans hkT).trans ha'
  have hscl : dot (M v) v = ‖v‖^2 * dot (M w) w := calc
    _ = dot (M (‖v‖ • w)) (‖v‖ • w) := by rw [he]
    _ = _ := by
      simp only [map_smul, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
  rw [hscl]
  exact (mul_le_mul_of_nonneg_right hl (sq_nonneg ‖v‖)).trans_eq (by ring)


theorem lowRankNPTTwo_singular_integrableOn_inverseTiltedSpeed_tail
    {ρ P : Operator} {k : Coord} {L : ℝ} (hρ : ρ.PosSemidef) (hP : P.IsHermitian)
    (hPP : P*P=P) (hk : k ∈ pptPauliDomain)
    (hAP : affineState pauliBasis k * (1-P) = 0)
    (hB : ∃ B : Operator, ρ*B=P)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k) :
    IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  obtain ⟨μ,hμ,Hμ⟩ := lowRankNPTTwo_singular_tail_coercivity hρ hP hPP hk hAP hB hL hmin
  let K := Ioi (1 : ℝ) ×ˢ initialTiltBall
  let m := (volume : Measure ℝ).restrict (Ioi 1)
  let n := (volume : Measure Coord).restrict initialTiltBall
  let V := fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖
  have hn : IsFiniteMeasure n := ⟨by
    simpa [n] using initialTiltBall_compact.measure_lt_top (μ := volume)⟩
  have hcont : ContinuousOn V K := by
    intro z hz
    have ht : 0 < z.1 := zero_lt_one.trans hz.1
    have H : ContinuousAt (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1) z := by
      apply continuousAt_pi.mpr
      intro i
      exact continuousAt_inverseTiltedVelocity_coord hρ ht z.2 i
    exact H.norm.continuousWithinAt
  have hVM : AEStronglyMeasurable V (m.prod n) := by
    dsimp only [m,n]
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod initialTiltBall_compact.measurableSet)
  have hV (y : Coord) (hy : y ∈ initialTiltBall) :
      Integrable (fun t => V (t,y)) m ∧ (∫ t, V (t,y) ∂m) ≤ 248/μ+1 := by
    let f := fun t => entropyObjective ρ (inverseTiltedPath hρ y t)
    let g := fun t => f t - L
    let d := fun t => deriv f t
    have hv : AEStronglyMeasurable (fun t => V (t,y)) m := by
      have hc : ContinuousOn (fun t => V (t,y)) (Ioi (1 : ℝ)) :=
        hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hy⟩)
      exact hc.aestronglyMeasurable measurableSet_Ioi
    refine speed_integrable_of_energy_gap (C := 248) (g := g) (d := d)
      (by norm_num) hμ hv ?_ ?_ ?_
    · intro t ht
      exact ((hasDerivAt_inverseTiltedEntropy hρ y (zero_lt_one.trans_le ht)).differentiableAt.hasDerivAt).sub_const L
    · intro t ht
      exact ⟨inverseTiltedPath_gap_nonneg hρ hL hmin (zero_le_one.trans ht) y,
        inverseTiltedPath_gap_uniform hρ hk hL (zero_lt_one.trans_le ht) hy⟩
    · intro t ht
      refine ⟨norm_nonneg _,?_⟩
      have ht0 : 0 < t := zero_lt_one.trans_le ht
      have hq' := (inverseTiltedPath_min hρ y t ht0.le).1
      rw [show -d t = dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t)
            (deriv (inverseTiltedPath hρ y) t))
            (deriv (inverseTiltedPath hρ y) t) from
        neg_deriv_inverseTiltedEntropy_eq_energy hρ y ht0]
      exact Hμ y hy t ht _
  change Integrable V (((volume : Measure ℝ).prod (volume : Measure Coord)).restrict K)
  dsimp only [K]
  rw [← Measure.prod_restrict]
  change Integrable V (m.prod n)
  refine (integrable_prod_iff' hVM).2 ⟨?_,?_⟩
  · exact (ae_restrict_mem initialTiltBall_compact.measurableSet).mono fun y hy => (hV y hy).1
  · have hMeas := hVM.norm.prod_swap.integral_prod_right'
    refine (integrable_const (248/μ+1)).mono' hMeas ?_
    filter_upwards [ae_restrict_mem initialTiltBall_compact.measurableSet (μ := (volume : Measure Coord))] with y hy
    have hEq : (∫ t, ‖V (t,y)‖ ∂m) = ∫ t, V (t,y) ∂m := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => Real.norm_of_nonneg (norm_nonneg _)
    rw [hEq,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hV y hy).2



#print axioms lowRankNPTTwo_singular_integrableOn_inverseTiltedSpeed_tail
theorem lowRankNPTTwo_mul_factor_iff_range_subset {X Y : Operator} :
    (∃ D : Operator, X * D = Y) ↔ LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin := by
  constructor
  · rintro ⟨D,rfl⟩ w ⟨v,rfl⟩
    exact ⟨D *ᵥ v,by simp [Matrix.mulVec_mulVec]⟩
  · intro h
    have hw (j : Basis) : Y *ᵥ (Pi.single j (1:ℂ)) ∈ LinearMap.range X.mulVecLin :=
      h ⟨Pi.single j 1,rfl⟩
    choose col hc using hw
    refine ⟨fun i j => col j i,?_⟩
    ext i j
    have h' := congrFun (hc j) i
    change (X *ᵥ col j) i = Y i j
    simpa only [Matrix.mulVec_single_one,Matrix.mulVecLin_apply,Matrix.col_apply] using h'

theorem lowRankNPTTwo_reverse_factor_of_rank_eq {X Y : Operator}
    (hr : X.rank = Y.rank) (hXY : ∃ D : Operator, X*D=Y) :
    ∃ D : Operator, Y*D=X := by
  apply lowRankNPTTwo_mul_factor_iff_range_subset.mpr
  have h := lowRankNPTTwo_mul_factor_iff_range_subset.mp hXY
  exact (Submodule.eq_of_le_of_finrank_eq h hr.symm).ge

#print axioms lowRankNPTTwo_reverse_factor_of_rank_eq

theorem lowRankNPTTwo_support_of_finite {ρ : Operator} (hρ : ρ.PosSemidef)
    {k : Coord} (hk : k ∈ pptPauliDomain) {L : ℝ}
    (hL : extendedEntropyObjective ρ k = (L : EReal)) :
    let A := affineState pauliBasis k
    let hA := positiveSemidefinite_iff_matrix.mp hk.1.1
    let P := lowRankSupport hA
    (1-P)*ρ = 0 := by
  let A := affineState pauliBasis k
  let hA : A.PosSemidef := positiveSemidefinite_iff_matrix.mp hk.1.1
  let P := lowRankSupport hA
  let F := lowRankSpectralMap hA
  let f := fun i : Basis => 1 - lowRankSupportWeight (hA.isHermitian.eigenvalues i)
  have he : F (diagonal fun i => (f i : ℂ)) = 1-P := by
    have h1 : (diagonal (fun i => (f i : ℂ)) : Operator) =
        1-diagonal (fun i => (lowRankSupportWeight (hA.isHermitian.eigenvalues i) : ℂ)) := by
      rw [← diagonal_one,diagonal_sub]
      congr 1
      funext i
      simp [f]
    rw [h1,map_sub,map_one]
    rfl
  have hf : ∀ i : Basis, 0 ≤ f i := fun i => by
    by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [f,lowRankSupportWeight,hi]
  have hQ : ((1:Operator)-P).PosSemidef := by
    rw [← he]
    change ((hA.isHermitian.eigenvectorUnitary : Operator) *
      diagonal (fun i => (f i : ℂ)) * (hA.isHermitian.eigenvectorUnitary : Operator)ᴴ).PosSemidef
    exact (Matrix.PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨by simpa using hf i, by simp⟩)).mul_mul_conjTranspose_same _
  apply lowRank_trace_psd_zero_mul hQ hρ
  rw [← he]
  change (F (diagonal fun i => (f i : ℂ)) * ρ).trace.re = 0
  rw [lowRank_spectral_weighted_trace hA f ρ]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : hA.isHermitian.eigenvalues i = 0
  · have hn := spectral_weight_nonneg hρ hA.isHermitian i
    have hz : ((F.symm ρ) i i).re = 0 := by
      change (((hA.isHermitian.eigenvectorUnitary : Operator)ᴴ * ρ *
        (hA.isHermitian.eigenvectorUnitary : Operator)) i i).re = 0
      by_contra hh
      have hpos := lt_of_le_of_ne hn (Ne.symm hh)
      have hz := extendedEntropy_top_of_positive_kernel_weight hρ hk.1 hA.isHermitian hi hpos
      rw [hL] at hz
      exact EReal.coe_ne_top L hz
    change f i * ((F.symm ρ) i i).re = 0
    rw [hz,mul_zero]
  · simp [f,lowRankSupportWeight,hi]

#print axioms lowRankNPTTwo_support_of_finite


theorem lowRankNPTTwo_matrix_kills_complement {A : Operator} (hA : A.PosSemidef) :
    A * (1-lowRankSupport hA) = 0 := by
  let F := lowRankSpectralMap hA
  let d := fun i => (hA.isHermitian.eigenvalues i : ℂ)
  let p := fun i => (lowRankSupportWeight (hA.isHermitian.eigenvalues i) : ℂ)
  have hA' : F (Matrix.diagonal d) = A := hA.isHermitian.spectral_theorem.symm
  have hp' : F (Matrix.diagonal p) = lowRankSupport hA := rfl
  have hdiag : Matrix.diagonal d * Matrix.diagonal p = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [d,p,lowRankSupportWeight,hi]
  rw [mul_sub,mul_one,sub_eq_zero]
  calc
    A = F (Matrix.diagonal d) := hA'.symm
    _ = F (Matrix.diagonal d * Matrix.diagonal p) := congrArg F hdiag.symm
    _ = A * lowRankSupport hA := by rw [map_mul,hA',hp']

#print axioms lowRankNPTTwo_matrix_kills_complement

theorem lowRankNPTTwo_support_factors_at_equal_rank {ρ : Operator} (hρ : ρ.PosSemidef)
    {k : Coord} (hk : k ∈ pptPauliDomain) {L : ℝ}
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hr : (affineState pauliBasis k).rank = ρ.rank) :
    ∃ P : Operator, P.IsHermitian ∧ P*P=P ∧
      affineState pauliBasis k*(1-P)=0 ∧ ∃ B : Operator, ρ*B=P := by
  let A := affineState pauliBasis k
  let hA : A.PosSemidef := positiveSemidefinite_iff_matrix.mp hk.1.1
  let P := lowRankSupport hA
  obtain ⟨hP,hPP,D,hD⟩ := lowRank_support_projector_and_factor hA
  have hz := lowRankNPTTwo_support_of_finite hρ hk hL
  change (1-P)*ρ=0 at hz
  have hPρ : P*ρ=ρ := by rwa [sub_mul,one_mul,sub_eq_zero,eq_comm] at hz
  obtain ⟨E,hE⟩ := lowRankNPTTwo_reverse_factor_of_rank_eq (X := A) (Y := ρ) hr
    ⟨D*ρ, by rw [← Matrix.mul_assoc,hD,hPρ]⟩
  exact ⟨P,hP,hPP,lowRankNPTTwo_matrix_kills_complement hA,E*D,
    by rw [← Matrix.mul_assoc,hE,hD]⟩

#print axioms lowRankNPTTwo_support_factors_at_equal_rank


theorem lowRankNPTTwo_integrableOn_inverseTiltedSpeed_tail_of_equal_rank_minimizer
    {ρ : Operator} {k : Coord} {L : ℝ} (hρ : ρ.PosSemidef) (hk : k ∈ pptPauliDomain)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k)
    (hr : (affineState pauliBasis k).rank = ρ.rank) :
    IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  obtain ⟨P,hP,hPP,hAP,hB⟩ := lowRankNPTTwo_support_factors_at_equal_rank hρ hk hL hr
  exact lowRankNPTTwo_singular_integrableOn_inverseTiltedSpeed_tail hρ hP hPP hk hAP hB hL hmin

#print axioms lowRankNPTTwo_integrableOn_inverseTiltedSpeed_tail_of_equal_rank_minimizer
end Vienna08
