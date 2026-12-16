module
public import Vienna08.LowRankFlatPPTSupport
public import Vienna08.LowRankBarrierEnergy

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped ComplexOrder Topology

namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 850000

theorem lowRank_exists_small_kernel {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) (v : Coord) :
    ∃ u ∈ Icc (1/4 : ℝ) (1/2), entropyCurvatureKernel ρ ((q,v),u) ≤
      4 * traceLogCurvature ρ (affineState pauliBasis q) (chartDirection pauliBasis v) := by
  let k := fun u : ℝ => entropyCurvatureKernel ρ ((q,v),u)
  have hA := positiveDefinite_iff_matrix.mp hq.1
  have hK : ContinuousOn k (Icc 0 1) := by
    intro u hu
    have hp := (logSegment_posDef hA hu).isUnit
    have hp' : Continuous (fun x : ℝ => ((q,v),x)) := continuous_const.prodMk continuous_id
    exact ((continuousAt_entropyCurvatureKernel ρ hp).comp hp'.continuousAt).continuousWithinAt
  have hI : IntervalIntegrable k volume 0 1 :=
    hK.intervalIntegrable_of_Icc (by norm_num)
  have hnon (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ k u := by
    have h := trace_mul_psd_nonneg hρ
      (resolventHessian_psd (logSegment_posDef hA hu).inv.posSemidef (chartDirection_isHermitian v))
    exact mul_nonneg (by linarith [hu.1]) (Complex.nonneg_iff.mp h).1
  have hsub : Icc (1/4 : ℝ) (1/2) ⊆ Icc 0 1 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (1/4:ℝ) ≤ 1/2)) (hK.mono hsub)
  have hwin : IntervalIntegrable k volume (1/4) (1/2) :=
    (hK.mono hsub).intervalIntegrable_of_Icc (by norm_num)
  have hb := intervalIntegral.integral_mono_on (by norm_num : (1/4:ℝ) ≤ 1/2)
    (intervalIntegrable_const (c := k u)) hwin (fun x hx => hm hx)
  have hj := intervalIntegral.integral_mono_interval (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1)
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hnon u ⟨hu.1.le,hu.2⟩) hI
  rw [intervalIntegral.integral_const] at hb
  norm_num at hb
  refine ⟨u,hu,?_⟩
  change k u ≤ 4 * ∫ u in (0:ℝ)..1, k u
  linarith only [hb,hj]

private theorem lowRank_kernel_nonneg_of_ppt {ρ : Operator}
    (hρ : ρ.PosSemidef) {q v : Coord} (hq : q ∈ pptPauliDomain)
    {u : ℝ} (hu : u ∈ Icc (1/4 : ℝ) (1/2)) :
    0 ≤ entropyCurvatureKernel ρ ((q,v),u) := by
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  let R := (logSegment A u)⁻¹
  have hp : A.PosSemidef := positiveSemidefinite_iff_matrix.mp hq.1.1
  have hR : R.PosDef := (logSegment_posDef_psd hp (by linarith [hu.1])
    (by linarith [hu.2])).inv
  have hh := trace_mul_psd_nonneg hρ
    (resolventHessian_psd hR.posSemidef (chartDirection_isHermitian v))
  change 0 ≤ (2*u) * (ρ * (R*V*R*V*R)).trace.re
  exact mul_nonneg (by linarith [hu.1]) (Complex.nonneg_iff.mp hh).1

private theorem lowRank_limit_zero_of_sandwich {x : ℕ → ℝ} {a C : ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hx : Tendsto x atTop (𝓝 a))
    (hp : ∀ n, 0 ≤ x n) (hb : ∀ n, x n ≤ C / ((φ n : ℝ)+1)) :
    a = 0 := by
  have hN : Tendsto (fun n => (φ n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (show Tendsto (fun n => (φ n : ℝ)) atTop atTop from
        tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have h1 := hN.const_div_atTop C
  exact le_antisymm (le_of_tendsto_of_tendsto' hx h1 hb) (ge_of_tendsto' hx hp)

theorem lowRank_flatPPT_coercivity_eventually {ρ P : Operator}
    (hPPT : isPPT ρ) {s : ℝ} (hs : 0 < s) (hscale : ρ = (s : ℂ) • P)
    (hflat : ∀ i,
      (positiveSemidefinite_iff_matrix.mp hPPT.1.1).isHermitian.eigenvalues i = 0 ∨
      (positiveSemidefinite_iff_matrix.mp hPPT.1.1).isHermitian.eigenvalues i = s) :
    let hρ := positiveSemidefinite_iff_matrix.mp hPPT.1.1
    ∃ μ T : ℝ, 0 < μ ∧ 1 ≤ T ∧ ∀ y ∈ initialTiltBall, ∀ t ≥ T,
      ∀ v : Coord, ‖v‖ = 1 →
      μ * t ≤ dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t) v) v := by
  let hρ := positiveSemidefinite_iff_matrix.mp hPPT.1.1
  let Q : Operator := 1-P
  obtain ⟨hP,hPP⟩ := lowRank_flat_support_projector hρ hs hscale hflat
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
  let L := fun p : Coord => (Q * affineState pauliBasis p).trace.re
  have hLC : Continuous L :=
    Complex.continuous_re.comp ((continuous_const.mul
      (continuous_matrix (continuous_affineState_entry pauliBasis))).matrix_trace)
  have hL0 : L a = 0 := by
    apply lowRank_limit_zero_of_sandwich hφ (hLC.continuousAt.tendsto.comp hLimq) (C := 248)
    · intro n
      exact (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hQpsd
        (positiveSemidefinite_iff_matrix.mp (hqP _).1.1))).1
    · intro n
      exact (inverseTiltedPath_flatPPT_supportLeakage hPPT hs hscale hflat _ (hy _) (ht₀ _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (ht _))
  have hA := positiveSemidefinite_iff_matrix.mp ha.1.1
  have hCp := continuousAt_entropyCurvatureKernel ρ (q := a) (v := b) (u := c)
    (logSegment_posDef_psd hA (by linarith [hc.1]) (by linarith [hc.2])).isUnit
  have hE0 : entropyCurvatureKernel ρ ((a,b),c) = 0 := by
    apply lowRank_limit_zero_of_sandwich hφ (hCp.tendsto.comp hzφ') (C := 4)
    · intro n
      exact lowRank_kernel_nonneg_of_ppt hρ (q := q (φ n)) (v := v (φ n))
        (hqP (φ n)) (hu (φ n))
    · intro n
      have hx := lowRank_flatPPT_combined_directional hPPT hs hscale hflat 0
        Matrix.PosSemidef.zero (by simpa only [sub_zero] using hQpsd)
        _ (hy (φ n)) (ht₀ (φ n)) (v (φ n))
      have hx1 := hh (φ n)
      have hx2 := hE (φ n)
      have hx' : traceLogCurvature ρ (affineState pauliBasis (q (φ n)))
          (chartDirection pauliBasis (v (φ n))) ≤ 1 / ((φ n : ℝ)+1) := by
        have hx' : t (φ n) * traceLogCurvature ρ (affineState pauliBasis (q (φ n)))
            (chartDirection pauliBasis (v (φ n))) ≤ H (y (φ n)) (t (φ n)) (v (φ n)) := by
          simpa only [zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero,
            zero_div, zero_pow (by decide : 2 ≠ 0), zero_add] using hx
        have hsmall := hx'.trans (le_of_lt hx1)
        exact le_of_mul_le_mul_left (by simpa only [div_eq_mul_inv, one_mul] using hsmall) (ht₀ _)
      exact hx2.trans (by
        convert mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℝ) ≤ 4) using 1
        ring)

  obtain ⟨B,hB,hQB,hBV⟩ := lowRank_flat_support_nondegenerate hρ hs hscale hflat ha hb hc hL0 hE0
  let D := fun w : Coord => (B * chartDirection pauliBasis w).trace.re ^ 2
  have hDC : Continuous D :=
    (Complex.continuous_re.comp (continuous_const.mul continuous_chartDirection).matrix_trace).pow 2
  have hD : D b = 0 := by
    apply lowRank_limit_zero_of_sandwich hφ (hDC.continuousAt.tendsto.comp hLimv) (C := 248^2)
    · intro n
      exact sq_nonneg _
    · intro n
      have hhB := lowRank_flatPPT_combined_directional hPPT hs hscale hflat B hB hQB
        _ (hy (φ n)) (ht₀ (φ n)) (v (φ n))
      let τ := t (φ n)
      let d := D (v (φ n))
      let N := (φ n : ℝ)+1
      have hτ : 0 < τ := ht₀ _
      have hτ1 : 1 ≤ τ := ht₁ _
      have hN : 0 < N := by dsimp [N]; positivity
      have hd : 0 ≤ d := sq_nonneg _
      have hnon := traceLogCurvature_nonneg hρ
        (positiveDefinite_iff_matrix.mp (hq (φ n)).1) (chartDirection_isHermitian (v (φ n)))
      have he : (τ * (B * chartDirection pauliBasis (v (φ n))).trace.re / 248)^2 ≤
          H (y (φ n)) τ (v (φ n)) := by
        exact (le_add_of_nonneg_right (mul_nonneg hτ.le hnon)).trans hhB
      have he' : τ * (τ * d / 248^2) ≤ H (y (φ n)) τ (v (φ n)) := by
        convert he using 1
        dsimp [d,D]
        ring
      have hu' : τ * (τ * d / 248^2) ≤ τ * (1/N) := by
        apply he'.trans
        simpa only [div_eq_mul_inv, one_mul] using (hh (φ n)).le
      have hsmall : τ * d / 248^2 ≤ 1/N := le_of_mul_le_mul_left hu' hτ
      change d ≤ 248^2 / N
      calc
        d ≤ τ*d := by simpa using mul_le_mul_of_nonneg_right hτ1 hd
        _ ≤ (1/N) * 248^2 := (div_le_iff₀ (by norm_num : (0:ℝ) < 248^2)).1 hsmall
        _ = _ := by ring
  exact (ne_of_gt (sq_pos_of_pos hBV)) hD

#print axioms lowRank_flatPPT_coercivity_eventually

end Vienna08
