module
public import Vienna08.LowRankNPTTwoSingular
public import Vienna08.LowRankNPTTwoSupportSpan
@[expose] public section
open Set Filter Matrix MeasureTheory
open scoped ComplexOrder Topology MatrixOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 500000
theorem lowRankNPTTwo_supportWeighted_barrier {A V Q : Operator} (hA : A.PosDef)
    (hV : V.IsHermitian) (hQ : Q.PosSemidef) :
    (Q * (V * V)).trace.re ≤ A.trace.re * (Q * A).trace.re * traceLogCurvature 1 A V := by
  let S := CFC.sqrt A
  have hS₀ : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSS : S * S = A := by
    simpa only [S, pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hS : S.PosDef := hS₀.posDef_iff_isUnit.mpr
    ((isUnit_mul_self_iff).mp (hSS.symm ▸ hA.isUnit))
  let Z := S⁻¹
  let W := Z * V * Z
  have hZ : Z.PosDef := hS.inv
  have hW : W.IsHermitian := by
    show (Z * V * Z).IsHermitian
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZ.isHermitian.eq,
      hV.eq, Matrix.mul_assoc]
  have hSd := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hW' : S * W * S = V := by
    have hSZ : S * Z = 1 := Matrix.mul_nonsing_inv S hSd
    have hZS : Z * S = 1 := Matrix.nonsing_inv_mul S hSd
    change S * (Z * V * Z) * S = V
    calc
      _ = (S * Z) * V * (Z * S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSZ, hZS, one_mul, mul_one]
  have ho : IsOpen {t : ℝ | positiveDefinite ((1 : Operator) + t • W)} := by
    apply isOpen_positiveDefinite_family
    · intro i j
      simp only [Matrix.add_apply, Matrix.smul_apply]
      fun_prop
    · intro t
      exact hermitian_iff_matrix.mpr
        (Matrix.isHermitian_one.add (hW.smul (IsSelfAdjoint.all t)))
  have h0 : (0 : ℝ) ∈ {t : ℝ | positiveDefinite ((1 : Operator) + t • W)} := by
    change positiveDefinite ((1 : Operator) + (0 : ℝ) • W)
    simpa only [zero_smul, add_zero] using
      positiveDefinite_iff_matrix.mpr (Matrix.PosDef.one : (1 : Operator).PosDef)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ((1 : Operator) + t • W).PosDef :=
    by
      have hpp : ∀ᶠ t : ℝ in 𝓝 0, positiveDefinite ((1 : Operator) + t • W) := ho.mem_nhds h0
      exact hpp.mono fun _ ht => positiveDefinite_iff_matrix.mp ht
  have hWQ : (W * S * Q * S * W).PosSemidef := by
    have h := hQ.conjTranspose_mul_mul_same (S*W)
    simpa only [Matrix.conjTranspose_mul,hS.isHermitian.eq,hW.eq,Matrix.mul_assoc] using h
  have hmul := lowRank_trace_mul_psd_le hWQ (show (S * S).PosSemidef from hSS.symm ▸ hA.posSemidef)
  have htr₁ : ((W*S*Q*S*W)*(S*S)).trace = (Q*((S*W*S)*(S*W*S))).trace := by
    calc
      _ = ((W*S)*(Q*S*W*(S*S))).trace := by simp only [Matrix.mul_assoc]
      _ = ((Q*S*W*(S*S))*(W*S)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have htr₂ : (W*S*Q*S*W).trace = (Q*S*(W*W)*S).trace := by
    calc
      _ = ((W*S)*(Q*S*W)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Q*S*W)*(W*S)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htr₁,htr₂] at hmul
  have h₁ := lowRank_supportWeighted_barrier_congr S W Q hS hW hQ hn
  rw [hSS] at hmul h₁
  rw [hW'] at hmul h₁
  have hpos := (Complex.nonneg_iff.mp hA.posSemidef.trace_nonneg).1
  exact hmul.trans (by simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left h₁ hpos)

#print axioms lowRank_supportVector_barrier

set_option maxRecDepth 4096 in

#print axioms lowRankNPTTwo_supportWeighted_barrier

theorem lowRankNPTTwo_strictComplement_tail_coercivity_eventually
    {ρ : Operator} (hρ : ρ.PosSemidef)
    (hcase : ∀ k ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k →
      (3 ≤ (Matrix.fromCols ρ (affineState pauliBasis k * ρ)).rank) ∨
      (∃ Q : Operator, Q.PosSemidef ∧
        (∀ u ∈ Icc (1/4 : ℝ) (3/8), 3 ≤ (Matrix.fromCols (lowRankResolvent k u * ρ) Q).rank) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ y ∈ initialTiltBall, ∀ t > (0 : ℝ),
          (Q * affineState pauliBasis (inverseTiltedPath hρ y t)).trace.re ≤ C/t)) :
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

  have heL := (hCont k w hk hr).tendsto.comp hzφ'
  have hsmall (n : ℕ) : traceLogCurvature ρ (affineState pauliBasis (q (φ n)))
      (chartDirection pauliBasis (v (φ n))) ≤ 1 / ((φ n : ℝ)+1) := by
    have hlt := (lowRankNPTTwo_entropy_curvature_le hρ (hq (φ n)) (ht₀ (φ n)).le
      (v (φ n))).trans (hh (φ n)).le
    apply le_of_mul_le_mul_left _ (ht₀ (φ n))
    simpa only [mul_one_div] using hlt
  have hbound (n : ℕ) : lowRankPairedKernel ρ ((q (φ n), v (φ n)),u (φ n)) ≤
      16 / ((φ n : ℝ)+1) := by
    exact (hE (φ n)).trans ((mul_le_mul_of_nonneg_left (hsmall n) (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring))
  have hnpos := le_of_tendsto_of_tendsto' heL (hN.const_div_atTop 16) hbound

  let A := affineState pauliBasis k
  let V := chartDirection pauliBasis w
  let R := lowRankResolvent k r
  let S := lowRankResolvent k (r+1/4)
  have hA : A.PosSemidef := positiveSemidefinite_iff_matrix.mp hk.1.1
  have hV : V.IsHermitian := chartDirection_isHermitian w
  have hR : R.PosDef := (logSegment_posDef_psd hA (by linarith [hr.1]) (by linarith [hr.2])).inv
  have hS : S.PosDef := (logSegment_posDef_psd hA (by linarith [hr.1]) (by linarith [hr.2])).inv
  have hR₀ := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hρ
      (resolventHessian_psd hR.posSemidef hV))).1
  have hS₀ := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hρ
      (resolventHessian_psd hS.posSemidef hV))).1
  change (2*r)*(ρ*(R*V*R*V*R)).trace.re +
      (2*(r+1/4))*(ρ*(S*V*S*V*S)).trace.re ≤ 0 at hnpos
  have hRz : (ρ*(R*V*R*V*R)).trace.re = 0 := by
    have hc : (2*r)*(ρ*(R*V*R*V*R)).trace.re ≤ 0 :=
      (le_add_of_nonneg_right (mul_nonneg (by linarith [hr.1]) hS₀)).trans hnpos
    exact le_antisymm (nonpos_of_mul_nonpos_right hc (by linarith [hr.1])) hR₀
  have hSzero : (ρ*(S*V*S*V*S)).trace.re = 0 := by
    rw [hRz,mul_zero,zero_add] at hnpos
    exact le_antisymm (nonpos_of_mul_nonpos_right hnpos (by linarith [hr.1])) hS₀
  rcases hcase k hk hmin with hspan | ⟨Q,hQ,hspan,C,hC,hLeak⟩
  · have hPair : 3 ≤ (Matrix.fromCols (R*ρ) (S*ρ)).rank :=
      hspan.trans (rank_supportColumns_le_resolventColumns ρ (affineState pauliBasis k)
        (u := r) (v := r+1/4) (by linarith)
        (logSegment_posDef_psd hA (by linarith [hr.1]) (by linarith [hr.2])).isUnit
        (logSegment_posDef_psd hA (by linarith [hr.1]) (by linarith [hr.2])).isUnit)
    have hh := trace_two_resolventEnergies_pos hρ hR hS hPair
      hV (chartDirection_trace_zero _) (chartDirection_ne_zero hw)
    rw [hRz,hSzero,add_zero] at hh
    exact (lt_irrefl _ hh)
  · have hVR := resolventEnergy_zero_implies_annihilation hρ hR hV hRz
    let J := fun v : Coord => (Q*(chartDirection pauliBasis v * chartDirection pauliBasis v)).trace.re
    have hJ : Continuous J :=
      Complex.continuous_re.comp ((continuous_const.mul
        (continuous_chartDirection.mul continuous_chartDirection)).matrix_trace)
    have hJs (n : ℕ) : J (v (φ n)) ≤ C/((φ n : ℝ)+1) := by
      let m := φ n
      let M := affineState pauliBasis (q m)
      let W := chartDirection pauliBasis (v m)
      have hM := positiveDefinite_iff_matrix.mp (hq m).1
      have hW := chartDirection_isHermitian (v m)
      have htr : M.trace.re = 1 := by
        have h : M.trace = 1 := (hqP m).1.2
        rw [h,Complex.one_re]
      have hb := lowRankNPTTwo_supportWeighted_barrier hM hW hQ
      have hm := lowRankNPTTwo_hessian_majorizes_terms hρ (hq m) (ht₀ m).le (v m)
      rw [htr,one_mul] at hb
      have hNon := traceLogCurvature_nonneg Matrix.PosSemidef.one hM hW
      calc
        _ ≤ (Q*M).trace.re * traceLogCurvature 1 M W := hb
        _ ≤ C/t m * traceLogCurvature 1 M W := mul_le_mul_of_nonneg_right
          (hLeak (y m) (hy m) (t m) (ht₀ m)) hNon
        _ ≤ C/t m * (t m / ((m : ℝ)+1)) := mul_le_mul_of_nonneg_left
          (hm.2.trans (hh m).le) (div_nonneg hC.le (ht₀ m).le)
        _ = C/((φ n : ℝ)+1) := by dsimp [m]; field_simp [(ht₀ (φ n)).ne']
    have hJz : J w = 0 := by
      apply le_antisymm (le_of_tendsto_of_tendsto' (hJ.continuousAt.tendsto.comp hLimv)
        (hN.const_div_atTop C) hJs)
      exact (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hQ (show (V*V).PosSemidef from by
        simpa only [hV.eq] using Matrix.posSemidef_conjTranspose_mul_self V))).1
    have hVQ : V * Q = 0 := by
      have h := resolventEnergy_zero_implies_annihilation hQ Matrix.PosDef.one hV
        (show (Q*((1:Operator)*V*1*V*1)).trace.re = 0 from by simpa [one_mul,mul_one] using hJz)
      rwa [mul_one] at h
    have hz : V * Matrix.fromCols (R*ρ) Q = 0 := by
      rw [Matrix.mul_fromCols, ← Matrix.mul_assoc, hVR, hVQ]
      ext i (j|j) <;> rfl
    have hrk := Matrix.rank_mul_ge V (Matrix.fromCols (R*ρ) Q)
    rw [hz,Matrix.rank_zero] at hrk
    have hc : Fintype.card Basis = 4 := by norm_num [Basis,Qubit]
    have hv := rank_two_le_of_hermitian_traceless hV (chartDirection_trace_zero _)
      (chartDirection_ne_zero hw)
    have hs : 3 ≤ (Matrix.fromCols (R*ρ) Q).rank := hspan r hr
    omega

#print axioms lowRankNPTTwo_strictComplement_tail_coercivity_eventually

theorem lowRankNPTTwo_strictComplement_tail_coercivity
    {ρ : Operator} (hρ : ρ.PosSemidef)
    (hcase : ∀ k ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k →
      (3 ≤ (Matrix.fromCols ρ (affineState pauliBasis k * ρ)).rank) ∨
      (∃ Q : Operator, Q.PosSemidef ∧
        (∀ u ∈ Icc (1/4 : ℝ) (3/8), 3 ≤ (Matrix.fromCols (lowRankResolvent k u * ρ) Q).rank) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ y ∈ initialTiltBall, ∀ t > (0 : ℝ),
          (Q * affineState pauliBasis (inverseTiltedPath hρ y t)).trace.re ≤ C/t)) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ y ∈ initialTiltBall, ∀ t ≥ (1 : ℝ), ∀ v : Coord,
      μ * t * ‖v‖^2 ≤ dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t) v) v := by
  obtain ⟨μ,T,hμ,hT,H⟩ := lowRankNPTTwo_strictComplement_tail_coercivity_eventually hρ hcase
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



theorem lowRankNPTTwo_strictComplement_integrableOn_inverseTiltedSpeed_tail
    {ρ : Operator} (hρ : ρ.PosSemidef)
    (hcase : ∀ k ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k →
      (3 ≤ (Matrix.fromCols ρ (affineState pauliBasis k * ρ)).rank) ∨
      (∃ Q : Operator, Q.PosSemidef ∧
        (∀ u ∈ Icc (1/4 : ℝ) (3/8), 3 ≤ (Matrix.fromCols (lowRankResolvent k u * ρ) Q).rank) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ y ∈ initialTiltBall, ∀ t > (0 : ℝ),
          (Q * affineState pauliBasis (inverseTiltedPath hρ y t)).trace.re ≤ C/t)) :
    IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  obtain ⟨k,hk,L,hL,hmin⟩ := exists_finite_ppt_entropy_minimum hρ
  obtain ⟨μ,hμ,Hμ⟩ := lowRankNPTTwo_strictComplement_tail_coercivity hρ hcase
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




#print axioms lowRankNPTTwo_strictComplement_integrableOn_inverseTiltedSpeed_tail

theorem lowRankNPTTwo_rank_fromCols_factor {X P Q D : Operator} (h : X*D=P) :
    (Matrix.fromCols P Q).rank ≤ (Matrix.fromCols X Q).rank := by
  have he : (Matrix.fromCols X Q) * Matrix.fromBlocks D 0 0 1 = Matrix.fromCols P Q := by
    rw [Matrix.fromCols_mul_fromBlocks]
    simp [h]
  rw [← he]
  exact Matrix.rank_mul_le_left _ _

theorem lowRankNPTTwo_trace_pt_selfAdjoint (B X : Operator) :
    (partialTranspose B * X).trace = (B * partialTranspose X).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,partialTranspose,Basis,Qubit,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

theorem lowRankNPTTwo_dual_leakage
    {ρ G B Q : Operator} {k : Coord} {L γ α : ℝ}
    (hρ : ρ.PosSemidef) (hk : k ∈ pptPauliDomain)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hγ : 0 < γ) (hB : B.PosSemidef)
    (hDual : G + partialTranspose B + γ • Q = (α : ℂ) • 1)
    (hGk : (G * affineState pauliBasis k).trace.re = α)
    (hGap : ∀ q ∈ strictDomain pauliBasis,
      (G*(affineState pauliBasis k-affineState pauliBasis q)).trace.re ≤ entropyObjective ρ q - L)
    (y : Coord) (hy : y ∈ initialTiltBall) {t : ℝ} (ht : 0 < t) :
    (Q * affineState pauliBasis (inverseTiltedPath hρ y t)).trace.re ≤ (248/γ)/t := by
  let q := inverseTiltedPath hρ y t
  let X := affineState pauliBasis q
  have hq := (inverseTiltedPath_min hρ y t ht.le).1
  have hXt : X.trace = 1 := affinePauli_trace _
  have htrans := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hB
    (positiveDefinite_iff_matrix.mp hq.2).posSemidef)).1
  have hId : (G*X).trace.re + (B*partialTranspose X).trace.re + γ*(Q*X).trace.re = α := by
    have he := congrArg (fun A : Operator => (A*X).trace.re) hDual
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, one_mul,hXt,smul_eq_mul,mul_one,Complex.ofReal_re] at he
    rw [lowRankNPTTwo_trace_pt_selfAdjoint] at he
    have hc : (γ • (Q*X).trace).re = γ*(Q*X).trace.re := by
      simp [Complex.real_smul,Complex.mul_re]
    rwa [hc] at he
  have hg := (hGap q hq).trans (inverseTiltedPath_gap_uniform hρ hk hL ht hy)
  change (G*(affineState pauliBasis k-X)).trace.re ≤ 248/t at hg
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,hGk] at hg
  have hle : γ*(Q*X).trace.re ≤ 248/t := by linarith
  calc
    _ ≤ (248/t)/γ := (le_div_iff₀ hγ).2 (by rwa [mul_comm])
    _ = _ := by ring

#print axioms lowRankNPTTwo_dual_leakage

end Vienna08
