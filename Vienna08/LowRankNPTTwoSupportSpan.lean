module
public import Vienna08.LowRankSchmidtCompact
public import Vienna08.LowRankPPTTail
public import Vienna08.LowRankSupportCriterion

@[expose] public section
open Matrix Set Filter MeasureTheory MeasureTheory
open scoped Topology ComplexOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000
set_option maxHeartbeats 1250000

theorem lowRankNPTTwo_entropy_curvature_le {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) {t : ℝ} (ht : 0 ≤ t) (v : Coord) :
    t * traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) ≤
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
  change _ ≤ -(dLogMixedMatrix A V V).trace.re -
    (dLogMixedMatrix (partialTranspose A) (partialTranspose V) (partialTranspose V)).trace.re -
    t * (ρ * dLogMixedMatrix A V V).trace.re
  rw [dLogMixedMatrix_diag, dLogMixedMatrix_diag]
  have h₁ := trace_dLogCurvature_eq_neg hA (1 : Operator) V
  have h₂ := trace_dLogCurvature_eq_neg hT (1 : Operator) (partialTranspose V)
  rw [one_mul] at h₁ h₂
  rw [h₁, h₂, trace_dLogCurvature_eq_neg hA]
  linarith only [hbar₁,hbar₂]

/-- The compactness argument only needs support expansion at actual entropy
minimizers, not on the entire PPT region traversed by central paths. -/
theorem lowRankNPTTwo_coercivity_of_minimizer_supportSpan {ρ : Operator}
    (hρ : ρ.PosSemidef)
    (hspan : ∀ q ∈ pptPauliDomain,
      IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q →
      3 ≤ (Matrix.fromCols ρ ((affineState pauliBasis q)*ρ)).rank) :
    ∃ μ T : ℝ, 0 < μ ∧ 1 ≤ T ∧ ∀ y ∈ initialTiltBall, ∀ t ≥ T,
      ∀ v : Coord, ‖v‖ = 1 →
      μ * t ≤ dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t) v) v := by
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
  choose u hu hE using fun n => lowRank_exists_small_pair_kernel hρ (hq n) (v n)
  let K := (pptPauliDomain ×ˢ Metric.sphere (0 : Coord) 1) ×ˢ Icc (1/4 : ℝ) (3/8)
  have hK : IsCompact K := (pptPauliDomain_compact.prod (isCompact_sphere _ _)).prod isCompact_Icc
  let z := fun n => ((q n,v n),u n)
  have hz (n : ℕ) : z n ∈ K := ⟨⟨hqP n,by simpa [Metric.mem_sphere,dist_zero_right] using hv n⟩,hu n⟩
  obtain ⟨⟨⟨k,w⟩,r⟩,hK0,φ,hφ,hzφ⟩ := hK.tendsto_subseq hz
  have hk : k ∈ pptPauliDomain := hK0.1.1
  have hr : r ∈ Icc (1/4 : ℝ) (3/8) := hK0.2
  have hw : w ≠ 0 := by
    have hh : ‖w‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hK0.1.2
    exact fun hz => by simp [hz] at hh
  have hzφ' : Tendsto (fun n => ((q (φ n), v (φ n)),u (φ n))) atTop (𝓝 ((k,w),r)) := hzφ
  have hcq : Continuous (fun p : (Coord × Coord) × ℝ => p.1.1) :=
    continuous_fst.comp continuous_fst
  have hcv : Continuous (fun p : (Coord × Coord) × ℝ => p.1.2) :=
    continuous_snd.comp continuous_fst
  have hLimq : Tendsto (fun n => q (φ n)) atTop (𝓝 k) := hcq.continuousAt.tendsto.comp hzφ'
  have hLimv : Tendsto (fun n => v (φ n)) atTop (𝓝 w) := hcv.continuousAt.tendsto.comp hzφ'
  have hCont (q v : Coord) {u : ℝ} (hq : q ∈ pptPauliDomain)
      (hu : u ∈ Icc (1/4 : ℝ) (3/8)) :
      ContinuousAt (lowRankPairedKernel ρ) ((q,v),u) := by
    have hp := positiveSemidefinite_iff_matrix.mp hq.1.1
    have h₁ := continuousAt_entropyCurvatureKernel ρ (q := q) (v := v) (u := u)
      (logSegment_posDef_psd hp (by linarith [hu.1]) (by linarith [hu.2])).isUnit
    have h₂ := continuousAt_entropyCurvatureKernel ρ (q := q) (v := v) (u := u+1/4)
      (logSegment_posDef_psd hp (by linarith [hu.1]) (by linarith [hu.2])).isUnit
    have hShift : Continuous (fun x : (Coord × Coord) × ℝ => (x.1,x.2+1/4)) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    let f : (Coord × Coord) × ℝ → (Coord × Coord) × ℝ := fun x => (x.1,x.2+1/4)
    have h₂' : ContinuousAt (entropyCurvatureKernel ρ) (f ((q,v),u)) := h₂
    have hSf : ContinuousAt f ((q,v),u) := hShift.continuousAt
    exact h₁.add (h₂'.comp hSf)

  obtain ⟨q₀,hq₀,L,hL,hm⟩ := exists_finite_ppt_entropy_minimum hρ
  have hN : Tendsto (fun n => (φ n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (show Tendsto (fun n => (φ n : ℝ)) atTop atTop from
        tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hGap (n : ℕ) : 0 ≤ entropyObjective ρ (q (φ n)) - L ∧
      entropyObjective ρ (q (φ n)) - L ≤ 248 / ((φ n : ℝ)+1) :=
    ⟨inverseTiltedPath_gap_nonneg hρ hL hm (ht₀ _).le _,
      (inverseTiltedPath_gap_uniform hρ hq₀ hL (ht₀ _) (hy _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (ht _))⟩
  have hlim0 : Tendsto (fun n => entropyObjective ρ (q (φ n)) - L) atTop (𝓝 0) :=
      squeeze_zero (fun n => (hGap n).1) (fun n => (hGap n).2) (hN.const_div_atTop 248)
  have hlim : Tendsto (fun n => entropyObjective ρ (q (φ n))) atTop (𝓝 L) := by
    simpa only [sub_add_cancel,zero_add] using hlim0.add_const L
  have hlim' : Tendsto (extendedEntropyObjective ρ ∘ fun n => q (φ n)) atTop (𝓝 (L : EReal)) := by
    apply (continuous_coe_real_ereal.continuousAt.tendsto.comp hlim).congr
    intro n
    exact (extendedEntropyObjective_strict hρ (hq _).1).symm
  have hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k := by
    have hk' := mapClusterPt_min_of_objective_tendsto
      ((lowerSemicontinuous_extendedEntropyObjective ρ).lowerSemicontinuousOn pptPauliDomain)
      hk (Eventually.of_forall fun n => hqP (φ n)) hlim' hLimq.mapClusterPt
    exact fun p hp => hk'.trans (hL ▸ hm hp)
  have hsupport := hspan k hk hmin
  have hpair (u : ℝ) (hu : u ∈ Icc (1/4 : ℝ) (3/8)) :
      3 ≤ (Matrix.fromCols (lowRankResolvent k u * ρ)
        (lowRankResolvent k (u+1/4) * ρ)).rank := by
    have hp := positiveSemidefinite_iff_matrix.mp hk.1.1
    exact hsupport.trans (rank_supportColumns_le_resolventColumns ρ (affineState pauliBasis k)
      (u := u) (v := u+1/4) (by linarith)
      (logSegment_posDef_psd hp (by linarith [hu.1]) (by linarith [hu.2])).isUnit
      (logSegment_posDef_psd hp (by linarith [hu.1]) (by linarith [hu.2])).isUnit)
  obtain ⟨c,hc,hc'⟩ := lowRankPairedKernel_uniform hρ (K := {k}) isCompact_singleton
    (by simpa using hk) (by intro p hp; rw [Set.mem_singleton_iff.mp hp]; exact hpair)
  have hwb : ‖w‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hK0.1.2
  have hpos := hc' k (Set.mem_singleton _) w hwb r hr
  have heL := (hCont k w hk hr).tendsto.comp hzφ'
  have hbound (n : ℕ) : lowRankPairedKernel ρ ((q (φ n), v (φ n)),u (φ n)) ≤
      16 / ((φ n : ℝ)+1) := by
    have hsmall := (lowRankNPTTwo_entropy_curvature_le hρ (hq (φ n)) (ht₀ (φ n)).le
      (v (φ n))).trans (hh (φ n)).le
    have hcurv : traceLogCurvature ρ (affineState pauliBasis (q (φ n)))
        (chartDirection pauliBasis (v (φ n))) ≤ 1 / ((φ n : ℝ)+1) := by
      apply le_of_mul_le_mul_left _ (ht₀ (φ n))
      simpa only [mul_one_div] using hsmall
    exact (hE (φ n)).trans ((mul_le_mul_of_nonneg_left hcurv (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring))
  have hnpos := le_of_tendsto_of_tendsto' heL (hN.const_div_atTop 16) hbound
  exact (not_lt_of_ge (hpos.trans hnpos)) hc


theorem lowRankNPTTwo_tail_coercivity_of_minimizer_supportSpan {ρ : Operator}
    (hρ : Matrix.PosSemidef ρ)
    (hspan : ∀ q ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q →
      3 ≤ (Matrix.fromCols ρ (affineState pauliBasis q * ρ)).rank) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ y ∈ initialTiltBall, ∀ t ≥ (1 : ℝ), ∀ v : Coord,
      μ * t * ‖v‖^2 ≤ dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t) v) v := by
  obtain ⟨μ,T,hμ,hT,H⟩ := lowRankNPTTwo_coercivity_of_minimizer_supportSpan hρ hspan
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

theorem lowRankNPTTwo_integrableOn_inverseTiltedSpeed_tail_of_minimizer_supportSpan {ρ : Operator}
    (hρ : Matrix.PosSemidef ρ)
    (hspan : ∀ q ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q →
      3 ≤ (Matrix.fromCols ρ (affineState pauliBasis q * ρ)).rank) :
    IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  obtain ⟨q,hq,L,hL,hm⟩ := exists_finite_ppt_entropy_minimum hρ
  obtain ⟨μ,hμ,Hμ⟩ := lowRankNPTTwo_tail_coercivity_of_minimizer_supportSpan hρ hspan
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
      exact ⟨inverseTiltedPath_gap_nonneg hρ hL hm (zero_le_one.trans ht) y,
        inverseTiltedPath_gap_uniform hρ hq hL (zero_lt_one.trans_le ht) hy⟩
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


#print axioms lowRankNPTTwo_integrableOn_inverseTiltedSpeed_tail_of_minimizer_supportSpan
#print axioms lowRankNPTTwo_coercivity_of_minimizer_supportSpan
end Vienna08

