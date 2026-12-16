module
public import Vienna08.LowRankSchmidtKernel
public import Vienna08.LowRankBarrierEnergy

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped ComplexOrder Topology

namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 850000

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

theorem lowRank_Schmidt_coercivity_eventually {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hne : a ≠ b) :
    let ρ := lowRankSchmidtPure a b
    let hρ := lowRankSchmidtPure_psd a b
    ∃ μ T : ℝ, 0 < μ ∧ 1 ≤ T ∧ ∀ y ∈ initialTiltBall, ∀ t ≥ T,
      ∀ v : Coord, ‖v‖ = 1 →
      μ * t ≤ dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t) v) v := by
  let ρ := lowRankSchmidtPure a b
  let hρ : ρ.PosSemidef := lowRankSchmidtPure_psd a b
  let Q := lowRankSchmidtQ
  have hQpsd : Q.PosSemidef := lowRankSchmidtQ_psd
  let C := 248/(1-lowRankSchmidtCrossCoeff a b)
  have hC0 : 0 < 1-lowRankSchmidtCrossCoeff a b :=
    sub_pos.mpr (lowRank_log_mean_coefficient_lt_one ha hb hne)
  have hC : 0 < C := div_pos (by norm_num) hC0
  have hleak (y : Coord) (hy : y ∈ initialTiltBall) {t : ℝ} (ht : 0 < t) :
      (Q * affineState pauliBasis (inverseTiltedPath hρ y t)).trace.re ≤ C/t := by
    rw [lowRankSchmidtQ_trace]
    simpa only [C, div_div] using lowRankSchmidt_NPT_supportLeakage ha hb hab hne y hy ht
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
  let L := fun p : Coord => (Q * affineState pauliBasis p).trace.re
  have hAff : Continuous (affineState pauliBasis) :=
    continuous_matrix (continuous_affineState_entry pauliBasis)
  have hLC : Continuous L :=
    Complex.continuous_re.comp ((continuous_const.mul hAff).matrix_trace)
  have hL0 : L k = 0 := by
    apply lowRank_limit_zero_of_sandwich hφ (hLC.continuousAt.tendsto.comp hLimq) (C := C)
    · intro n
      exact (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hQpsd
        (positiveSemidefinite_iff_matrix.mp (hqP _).1.1))).1
    · intro n
      exact (hleak _ (hy _) (ht₀ _)).trans (div_le_div_of_nonneg_left hC.le (by positivity) (ht _))
  let A := affineState pauliBasis k
  let x := (A (0,0) (0,0)).re
  let z' := (A (1,1) (1,1)).re
  have hFace : A = lowRankSchmidtDiagonal x z' :=
    lowRankSchmidt_face_diagonal hk (by
      change (lowRankSchmidtQ * A).trace.re = 0 at hL0
      rwa [lowRankSchmidtQ_trace] at hL0)
  have hA : A.PosSemidef := positiveSemidefinite_iff_matrix.mp hk.1.1
  have hx : 0 ≤ x := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := (0,0)))).1
  have hZ : 0 ≤ z' := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := (1,1)))).1
  have hsum : x+z'=1 := by
    have ht := congrArg Complex.re (affinePauli_trace k)
    change A.trace.re = (1 : ℂ).re at ht
    rw [hFace] at ht
    simpa [lowRankSchmidtDiagonal, lowRankSchmidtSpectrum, Matrix.trace_diagonal,
      Basis,Qubit,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.re_sum] using ht
  have hxz : x ≠ z' := by
    intro he
    have ex : x = 1/2 := by linarith only [he,hsum]
    have ez : z' = 1/2 := by linarith only [he,hsum]
    have hTr : (ρ * A).trace.re = 1/2 := by
      change (lowRankSchmidtPure a b * A).trace.re = 1/2
      rw [hFace, lowRankSchmidtPure_trace_mul ha.le hb.le]
      norm_num [lowRankSchmidtDiagonal,lowRankSchmidtSpectrum,Matrix.diagonal_apply,ex,ez]
      linarith only [hab]
    have hN : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
        (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
    have htTop : Tendsto t atTop atTop := tendsto_atTop_mono ht hN
    have hCL : Continuous (fun p : Coord => (ρ * affineState pauliBasis p).trace.re) :=
      Complex.continuous_re.comp ((continuous_const.mul hAff).matrix_trace)
    have hT := hCL.continuousAt.tendsto.comp hLimq
    change Tendsto _ atTop (𝓝 ((ρ * A).trace.re)) at hT
    rw [hTr] at hT
    exact lowRankSchmidt_no_balanced_overlap_limit ha hb hab hne (y ∘ φ)
      (fun n => hy (φ n)) (t ∘ φ) (fun n => ht₀ (φ n))
      (htTop.comp hφ.tendsto_atTop) hT
  have htest (B : Operator) (hB : B.PosSemidef) (hQB : (Q-B).PosSemidef)
      (n : ℕ) :
      (t n * (B * chartDirection pauliBasis (v n)).trace.re/C)^2 +
        t n * traceLogCurvature ρ (affineState pauliBasis (q n))
          (chartDirection pauliBasis (v n)) ≤ H (y n) (t n) (v n) := by
    apply lowRank_tilted_combined_of_test_leakage (hq n) (ht₀ n) hC B hB _ (v n)
    have hA' : (affineState pauliBasis (q n)).PosSemidef :=
      positiveSemidefinite_iff_matrix.mp (hqP n).1.1
    have hh := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hQB hA')).1
    rw [sub_mul,Matrix.trace_sub,Complex.sub_re] at hh
    exact (sub_nonneg.mp hh).trans (hleak (y n) (hy n) (ht₀ n))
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
  have hKernelNonneg (q v : Coord) {u : ℝ} (hq : q ∈ pptPauliDomain)
      (hu0 : 0 ≤ u) (hu1 : u < 1) :
      0 ≤ entropyCurvatureKernel ρ ((q,v),u) := by
    let A' := affineState pauliBasis q
    let W := chartDirection pauliBasis v
    let R := (logSegment A' u)⁻¹
    have hp : A'.PosSemidef := positiveSemidefinite_iff_matrix.mp hq.1.1
    have hR : R.PosDef := (logSegment_posDef_psd hp hu0 hu1).inv
    have hh := trace_mul_psd_nonneg hρ
      (resolventHessian_psd hR.posSemidef (chartDirection_isHermitian v))
    change 0 ≤ (2*u) * (ρ * (R*W*R*W*R)).trace.re
    exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp hh).1
  have hE0 : lowRankPairedKernel ρ ((k,w),r) = 0 := by
    apply lowRank_limit_zero_of_sandwich hφ ((hCont k w hk hr).tendsto.comp hzφ') (C := 16)
    · intro n
      have hU := hu (φ n)
      exact add_nonneg
        (hKernelNonneg _ _ (hqP (φ n)) (by linarith [hU.1]) (by linarith [hU.2]))
        (hKernelNonneg _ _ (u := u (φ n)+1/4) (hqP (φ n))
          (by linarith [hU.1]) (by linarith [hU.2]))
    · intro n
      have hx := htest 0 Matrix.PosSemidef.zero (by simpa only [sub_zero] using hQpsd) (φ n)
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
        convert mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℝ) ≤ 16) using 1
        ring)

  let W := chartDirection pauliBasis w
  have hW : W.IsHermitian := chartDirection_isHermitian w
  have hh₀ : entropyCurvatureKernel ρ ((k,w),r) = 0 := by
    have h0 := hKernelNonneg k w hk (u := r) (by linarith [hr.1]) (by linarith [hr.2])
    have h1 := hKernelNonneg k w hk (u := r+1/4) (by linarith [hr.1]) (by linarith [hr.2])
    unfold lowRankPairedKernel at hE0
    linarith only [hE0,h0,h1]
  have hh₁ : entropyCurvatureKernel ρ ((k,w),r+1/4) = 0 := by
    change entropyCurvatureKernel ρ ((k,w),r) + _ = 0 at hE0
    rw [hh₀,zero_add] at hE0
    exact hE0
  have hann {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
      (hh : entropyCurvatureKernel ρ ((k,w),u) = 0) :
      W * (logSegment A u)⁻¹ * ρ = 0 := by
    let R := (logSegment A u)⁻¹
    have hR : R.PosDef := (logSegment_posDef_psd hA hu0.le hu1).inv
    change (2*u) * (ρ*(R*W*R*W*R)).trace.re = 0 at hh
    exact resolventEnergy_zero_implies_annihilation hρ hR hW
      ((mul_eq_zero.mp hh).resolve_left (by positivity))
  have hAnn₁ := hann (u := r) (by linarith [hr.1]) (by linarith [hr.2]) hh₀
  have hAnn₂ := hann (u := r+1/4) (by linarith [hr.1]) (by linarith [hr.2]) hh₁
  rw [hFace] at hAnn₁ hAnn₂
  have hWP : W * (1-Q) = 0 := lowRankSchmidt_twoResolvent_annihilation ha hb hx hZ hxz
    (by linarith [hr.1]) (by linarith [hr.2]) (by linarith [hr.1]) (by linarith [hr.2])
    (by intro he; linarith) W hAnn₁ hAnn₂
  have hWQ : W*Q = W := by rw [mul_sub,mul_one,sub_eq_zero] at hWP; exact hWP.symm
  have hQh : Q.IsHermitian := hQpsd.isHermitian
  have hQW : Q*W=W := by
    have hh := congrArg Matrix.conjTranspose hWQ
    simpa only [Matrix.conjTranspose_mul,hW.eq,hQh.eq] using hh
  obtain ⟨B,hB,hQB,hBV⟩ := lowRank_trace_psd_test_detect hQh lowRankSchmidtQ_idem hW
    hQW (chartDirection_trace_zero w) (chartDirection_ne_zero hw)
  let D := fun w : Coord => (B * chartDirection pauliBasis w).trace.re ^ 2
  have hDC : Continuous D :=
    (Complex.continuous_re.comp (continuous_const.mul continuous_chartDirection).matrix_trace).pow 2
  have hD : D w = 0 := by
    apply lowRank_limit_zero_of_sandwich hφ (hDC.continuousAt.tendsto.comp hLimv) (C := C^2)
    · intro n
      exact sq_nonneg _
    · intro n
      have hhB := htest B hB hQB (φ n)
      let τ := t (φ n)
      let d := D (v (φ n))
      let N := (φ n : ℝ)+1
      have hτ : 0 < τ := ht₀ _
      have hτ1 : 1 ≤ τ := ht₁ _
      have hN : 0 < N := by dsimp [N]; positivity
      have hd : 0 ≤ d := sq_nonneg _
      have hnon := traceLogCurvature_nonneg hρ
        (positiveDefinite_iff_matrix.mp (hq (φ n)).1) (chartDirection_isHermitian (v (φ n)))
      have he : (τ * (B * chartDirection pauliBasis (v (φ n))).trace.re / C)^2 ≤
          H (y (φ n)) τ (v (φ n)) := by
        exact (le_add_of_nonneg_right (mul_nonneg hτ.le hnon)).trans hhB
      have he' : τ * (τ * d / C^2) ≤ H (y (φ n)) τ (v (φ n)) := by
        convert he using 1
        dsimp [d,D]
        ring
      have hu' : τ * (τ * d / C^2) ≤ τ * (1/N) := by
        apply he'.trans
        simpa only [div_eq_mul_inv, one_mul] using (hh (φ n)).le
      have hsmall : τ * d / C^2 ≤ 1/N := le_of_mul_le_mul_left hu' hτ
      change d ≤ C^2 / N
      calc
        d ≤ τ*d := by simpa using mul_le_mul_of_nonneg_right hτ1 hd
        _ ≤ (1/N) * C^2 := (div_le_iff₀ (sq_pos_of_pos hC)).1 hsmall
        _ = _ := by ring
  exact (ne_of_gt (sq_pos_of_pos hBV)) hD

#print axioms lowRank_Schmidt_coercivity_eventually

end Vienna08
