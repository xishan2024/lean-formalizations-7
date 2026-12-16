module
public import Vienna08.LowRankNPTTwoSingularDerivative
public import Vienna08.LowRankNPTTwoDecomposable
@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 4500
set_option maxHeartbeats 950000
theorem lowRankNPTTwo_decomposable_of_density_PPT_nonneg
    {Z : Operator} (hZ : Z.IsHermitian)
    (h : ∀ A : Operator, isPPT A → 0 ≤ (Z*A).trace.re) :
    Z ∈ lowRankNPTTwo_decomposableCone := by
  apply lowRankNPTTwo_decomposable_of_ppt_nonneg hZ
  intro A hA hT
  by_cases h0 : A = 0
  · simp [h0]
  · have ht0 := (Complex.nonneg_iff.mp hA.trace_nonneg).1
    have ht : 0 < A.trace.re := by
      refine lt_of_le_of_ne ht0 ?_
      intro he
      exact h0 (hA.trace_eq_zero_iff.mp (Complex.ext he.symm ((Complex.nonneg_iff.mp hA.trace_nonneg).2.symm)))
    let r := A.trace.re
    let X := r⁻¹ • A
    have htr : A.trace = (r : ℂ) :=
      Complex.ext rfl ((Complex.nonneg_iff.mp hA.trace_nonneg).2.symm)
    have hX : isPPT X := by
      refine ⟨⟨positiveSemidefinite_iff_matrix.mpr (hA.smul (inv_nonneg.mpr ht.le)),?_⟩,?_⟩
      · change X.trace = 1
        rw [show X = r⁻¹ • A from rfl,Matrix.trace_smul,htr,Complex.real_smul,
          Complex.ofReal_inv,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
      · rw [show X = r⁻¹ • A from rfl,lowRankNPTTwo_pt_smul]
        exact positiveSemidefinite_iff_matrix.mpr (hT.smul (inv_nonneg.mpr ht.le))
    have hb := h X hX
    change 0 ≤ (Z*(r⁻¹ • A)).trace.re at hb
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul] at hb
    exact nonneg_of_mul_nonneg_right hb (inv_pos.mpr ht)

theorem lowRankNPTTwo_entropy_KKT
    {ρ : Operator} {k : Coord} {L : ℝ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace=1) (hk : k ∈ pptPauliDomain)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k) :
    let A := affineState pauliBasis k
    let G := dLog (lowRankNPTTwo_augmented A (positiveSemidefinite_iff_matrix.mp hk.1.1)) ρ
    G.PosSemidef ∧ (G*A).trace.re = 1 ∧
      ∃ B C : Operator, B.PosSemidef ∧ C.PosSemidef ∧ G+partialTranspose B+C=1 ∧
        B*partialTranspose A=0 ∧ C*A=0 := by
  let A := affineState pauliBasis k
  let hA := positiveSemidefinite_iff_matrix.mp hk.1.1
  let G := dLog (lowRankNPTTwo_augmented A hA) ρ
  have hg : G.PosSemidef := lowRankNPTTwo_dLog_psd (lowRankNPTTwo_augmented_posDef hA) hρ
  have hga : (G*A).trace.re=1 := lowRankNPTTwo_augmented_pairing_normalization hρ hρtr hk hL
  have hd : (1-G : Operator) ∈ lowRankNPTTwo_decomposableCone := by
    apply lowRankNPTTwo_decomposable_of_density_PPT_nonneg (Matrix.isHermitian_one.sub hg.isHermitian)
    intro X hX
    have hr : affineState pauliBasis (pauliCoordinates X) = X :=
      affinePauli_reconstruct (hermitian_iff_matrix.mpr (positiveSemidefinite_iff_matrix.mp hX.1.1).isHermitian)
        (show X.trace=1 from hX.1.2)
    have hq : pauliCoordinates X ∈ pptPauliDomain := by change isPPT _; rwa [hr]
    have hb := lowRankNPTTwo_augmented_linear_PPT_max hρ hk hL hmin _ hq
    change (G*affineState pauliBasis (pauliCoordinates X)).trace.re ≤ (G*A).trace.re at hb
    rw [hr,hga] at hb
    rw [Matrix.sub_mul,one_mul,Matrix.trace_sub,Complex.sub_re,show X.trace=1 from hX.1.2,Complex.one_re]
    linarith
  obtain ⟨B,C,hB,hC,hD⟩ := hd
  have hEq : G+partialTranspose B+C=1 := by
    calc
      _ = G + (C+partialTranspose B) := by abel
      _ = 1 := by rw [← hD]; abel
  have hT := positiveSemidefinite_iff_matrix.mp hk.2
  have hBt := trace_mul_psd_nonneg hB hT
  have hCt := trace_mul_psd_nonneg hC hA
  have hh := congrArg (fun Z : Operator => (Z*A).trace.re) hEq
  simp only [Matrix.add_mul,Matrix.trace_add,Complex.add_re,one_mul,
    lowRankNPTTwo_trace_pt_selfAdjoint,hga,show A.trace=1 from hk.1.2,Complex.one_re] at hh
  have hBt0 : (B*partialTranspose A).trace.re = 0 := by
    linarith [(Complex.nonneg_iff.mp hBt).1,(Complex.nonneg_iff.mp hCt).1]
  have hCt0 : (C*A).trace.re = 0 := by
    linarith [(Complex.nonneg_iff.mp hBt).1,(Complex.nonneg_iff.mp hCt).1]
  exact ⟨hg,hga,B,C,hB,hC,hEq,lowRank_trace_psd_zero_mul hB hT hBt0,
    lowRank_trace_psd_zero_mul hC hA hCt0⟩

#print axioms lowRankNPTTwo_entropy_KKT


theorem lowRankNPTTwo_support_factor_of_finite {ρ : Operator} (hρ : ρ.PosSemidef)
    {k : Coord} (hk : k ∈ pptPauliDomain) {L : ℝ}
    (hL : extendedEntropyObjective ρ k = (L : EReal)) :
    ∃ E : Operator, affineState pauliBasis k * E = ρ := by
  let A := affineState pauliBasis k
  let hA := positiveSemidefinite_iff_matrix.mp hk.1.1
  let P := lowRankSupport hA
  obtain ⟨_,_,D,hD⟩ := lowRank_support_projector_and_factor hA
  have hz := lowRankNPTTwo_support_of_finite hρ hk hL
  change (1-P)*ρ=0 at hz
  have hl : P*ρ=ρ := by rwa [Matrix.sub_mul,one_mul,sub_eq_zero,eq_comm] at hz
  exact ⟨D*ρ,by rw [← Matrix.mul_assoc,hD,hl]⟩

theorem lowRankNPTTwo_factor_of_fromCols_rank {A ρ : Operator}
    (h : (Matrix.fromCols ρ (A*ρ)).rank ≤ ρ.rank) :
    ∃ D : Operator, ρ * D = A*ρ := by
  let K := (Matrix.fromCols ρ (A*ρ)).mulVecLin
  have h1 : LinearMap.range ρ.mulVecLin ≤ LinearMap.range K := by
    rintro _ ⟨v,rfl⟩
    refine ⟨Sum.elim v (0 : Basis → ℂ),?_⟩
    change Matrix.fromCols ρ (A*ρ) *ᵥ Sum.elim v (0 : Basis → ℂ) = ρ*ᵥ v
    simp [Matrix.fromCols_mulVec_sumElim]
  have h2 : LinearMap.range (A*ρ).mulVecLin ≤ LinearMap.range K := by
    rintro _ ⟨v,rfl⟩
    refine ⟨Sum.elim (0 : Basis → ℂ) v,?_⟩
    change Matrix.fromCols ρ (A*ρ) *ᵥ Sum.elim (0 : Basis → ℂ) v = (A*ρ)*ᵥ v
    simp [Matrix.fromCols_mulVec_sumElim]
  have h3 : LinearMap.range ρ.mulVecLin = LinearMap.range K :=
    Submodule.eq_of_le_of_finrank_le h1 h
  exact lowRankNPTTwo_mul_factor_iff_range_subset.mpr (h2.trans h3.ge)

theorem lowRankNPTTwo_support_commutes_of_factor {A ρ : Operator}
    (hA : A.IsHermitian) (hρ : ρ.PosSemidef)
    (h : ∃ D : Operator, ρ*D=A*ρ) :
    let P := lowRankSupport hρ
    A*P=P*A := by
  let P := lowRankSupport hρ
  obtain ⟨hP,_,B,hB⟩ := lowRank_support_projector_and_factor hρ
  change ρ*B=P at hB
  obtain ⟨D,hD⟩ := h
  have hr : ρ*P=ρ := by
    have hz := lowRankNPTTwo_matrix_kills_complement hρ
    change ρ*(1-P)=0 at hz
    rwa [Matrix.mul_sub,mul_one,sub_eq_zero,eq_comm] at hz
  have hl : P*ρ=ρ := by
    have hPh : P.IsHermitian := hP
    simpa only [Matrix.conjTranspose_mul,hρ.isHermitian.eq,hPh.eq] using congrArg Matrix.conjTranspose hr
  have hAP : A*P=ρ*(D*B) := by
    rw [← hB,← Matrix.mul_assoc,← hD,Matrix.mul_assoc]
  have hPAP : P*A*P=A*P := by
    rw [Matrix.mul_assoc,hAP,← Matrix.mul_assoc,hl]
  have hPA : P*A*P=P*A := by
    have hP' : P.IsHermitian := hP
    simpa only [Matrix.conjTranspose_mul,hA.eq,hP'.eq,Matrix.mul_assoc] using congrArg Matrix.conjTranspose hPAP
  exact hPAP.symm.trans hPA

theorem lowRankNPTTwo_inv_commutes {M P : Operator} (hM : IsUnit M)
    (h : M*P=P*M) : M⁻¹*P=P*M⁻¹ := by
  have hMu := (Matrix.isUnit_iff_isUnit_det _).mp hM
  calc
    _ = M⁻¹*(P*M)*M⁻¹ := by
      rw [Matrix.mul_assoc M⁻¹,Matrix.mul_assoc P,Matrix.mul_nonsing_inv _ hMu,mul_one]
    _ = _ := by rw [← h,← Matrix.mul_assoc M⁻¹,Matrix.nonsing_inv_mul _ hMu,one_mul]

theorem lowRankNPTTwo_entropy_G_rank_if_no_span_growth {ρ : Operator} (hρ : ρ.PosSemidef)
    {k : Coord} (hk : k ∈ pptPauliDomain) {L : ℝ}
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hspan : (Matrix.fromCols ρ (affineState pauliBasis k*ρ)).rank ≤ ρ.rank) :
    let A := affineState pauliBasis k
    let G := dLog (lowRankNPTTwo_augmented A (positiveSemidefinite_iff_matrix.mp hk.1.1)) ρ
    G.rank = ρ.rank := by
  let A := affineState pauliBasis k
  let hA := positiveSemidefinite_iff_matrix.mp hk.1.1
  let P := lowRankSupport hρ
  let Q := 1-lowRankSupport hA
  let N := lowRankNPTTwo_augmented A hA
  obtain ⟨hP,_,B,hB⟩ := lowRank_support_projector_and_factor hρ
  have hAr : A*P=P*A := lowRankNPTTwo_support_commutes_of_factor hA.isHermitian hρ
    (lowRankNPTTwo_factor_of_fromCols_rank hspan)
  have hz : Q*ρ=0 := lowRankNPTTwo_support_of_finite hρ hk hL
  have hQP : Q*P=0 := by
    have hB' : ρ*B=P := hB
    rw [← hB',← Matrix.mul_assoc,hz,zero_mul]
  have hPQ : P*Q=0 := by
    have hP' : P.IsHermitian := hP
    have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub (lowRank_support_projector_and_factor hA).1
    simpa only [Matrix.conjTranspose_mul,hP'.eq,hQ.eq,Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hQP
  have hNP : N*P=P*N := by
    change (A+Q)*P=P*(A+Q)
    rw [Matrix.add_mul,Matrix.mul_add,hQP,hPQ,add_zero,add_zero,hAr]
  have hNM (u : ℝ) : logSegment N u*P=P*logSegment N u := by
    simp only [logSegment,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,hNP]
  have hr : ρ*P=ρ := by
    have hz' := lowRankNPTTwo_matrix_kills_complement hρ
    change ρ*(1-P)=0 at hz'
    rwa [Matrix.mul_sub,mul_one,sub_eq_zero,eq_comm] at hz'
  have hN := lowRankNPTTwo_augmented_posDef hA
  exact lowRankNPTTwo_dLog_rank_of_support_commutes hN hρ hr
    (fun u hu => lowRankNPTTwo_inv_commutes (logSegment_isUnit hN hu) (hNM u)) ⟨B,hB⟩

#print axioms lowRankNPTTwo_entropy_G_rank_if_no_span_growth

theorem lowRankNPTTwo_rank_fromCols_both {X Y : Operator} :
    LinearMap.range X.mulVecLin ≤ LinearMap.range (Matrix.fromCols X Y).mulVecLin ∧
    LinearMap.range Y.mulVecLin ≤ LinearMap.range (Matrix.fromCols X Y).mulVecLin := by
  constructor
  · rintro _ ⟨v,rfl⟩
    refine ⟨Sum.elim v (0 : Basis → ℂ),?_⟩
    change Matrix.fromCols X Y *ᵥ Sum.elim v (0 : Basis → ℂ) = X*ᵥ v
    simp [Matrix.fromCols_mulVec_sumElim]
  · rintro _ ⟨v,rfl⟩
    refine ⟨Sum.elim (0 : Basis → ℂ) v,?_⟩
    change Matrix.fromCols X Y *ᵥ Sum.elim (0 : Basis → ℂ) v = Y*ᵥ v
    simp [Matrix.fromCols_mulVec_sumElim]

theorem lowRankNPTTwo_fromCols_rank_ge_three_of_separated
    {X P C : Operator} (hXP : ∃ D : Operator, X*D=P)
    (hPr : P.rank=2) (hPP : P*P=P) (hPC : P*C=0) (hC : C≠0) :
    3 ≤ (Matrix.fromCols X C).rank := by
  have hRange1 := (lowRankNPTTwo_mul_factor_iff_range_subset.mp hXP).trans
    (lowRankNPTTwo_rank_fromCols_both (X := X) (Y := C)).1
  have hRange2 := (lowRankNPTTwo_rank_fromCols_both (X := X) (Y := C)).2
  by_contra! h
  have hrle : (Matrix.fromCols X C).rank ≤ P.rank := by omega
  have hh : LinearMap.range P.mulVecLin = LinearMap.range (Matrix.fromCols X C).mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hRange1 hrle
  have hCR : LinearMap.range C.mulVecLin ≤ LinearMap.range P.mulVecLin := hRange2.trans hh.ge
  obtain ⟨D,hD⟩ := lowRankNPTTwo_mul_factor_iff_range_subset.mpr hCR
  apply hC
  calc
    C = P*D := hD.symm
    _ = P*(P*D) := by rw [← Matrix.mul_assoc,hPP]
    _ = 0 := by rw [hD,hPC]

theorem lowRankNPTTwo_nonzero_PSD_trace {C : Operator} (hC : C.PosSemidef) (hC₀ : C≠0) :
    0 < C.trace.re := by
  have hh := (Complex.nonneg_iff.mp hC.trace_nonneg)
  refine lt_of_le_of_ne hh.1 ?_
  intro hz
  exact hC₀ (hC.trace_eq_zero_iff.mp (Complex.ext hz.symm hh.2.symm))

theorem lowRankNPTTwo_rank_one_PSD_normalize {B : Operator} (hB : B.PosSemidef) (hBr : B.rank=1) :
    ∃ (β : ℝ) (N : Operator), 0 < β ∧ N.PosSemidef ∧ N.rank=1 ∧ N.trace=1 ∧ B=β•N := by
  have hB₀ : B≠0 := by intro hb; rw [hb,Matrix.rank_zero] at hBr; omega
  let β := B.trace.re
  have hβ : 0 < β := lowRankNPTTwo_nonzero_PSD_trace hB hB₀
  let N := β⁻¹ • B
  refine ⟨β,N,hβ,hB.smul (inv_nonneg.mpr hβ.le),?_,?_,?_⟩
  · change (β⁻¹ • B).rank=1
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (Matrix.rank_smul_of_mem_nonZeroDivisors B
      (mem_nonZeroDivisors_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hβ.ne')))).trans hBr
  · have ht : B.trace = (β : ℂ) := Complex.ext rfl ((Complex.nonneg_iff.mp hB.trace_nonneg).2.symm)
    change (β⁻¹ • B).trace=1
    rw [Matrix.trace_smul,ht,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hβ.ne')]
  · change B=β • (β⁻¹ • B)
    rw [smul_smul,mul_inv_cancel₀ hβ.ne',one_smul]

theorem lowRankNPTTwo_strictSlack_of_KKT
    {A G B C : Operator} (hA : A.PosSemidef) (hT : (partialTranspose A).PosSemidef) (hAr : 3 ≤ A.rank)
    (hG : G.PosSemidef) (hGr : G.rank=2) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hEq : G+partialTranspose B+C=1)
    (hBt : B*partialTranspose A=0) (hCt : C*A=0) : C≠0 := by
  have hT3 := lowRankNPTTwo_pt_rank_ge_three_of_rank_ge_three hA hT hAr
  have hB1 := Matrix.rank_mul_ge B (partialTranspose A)
  have hC1 := Matrix.rank_mul_ge C A
  rw [hBt,Matrix.rank_zero] at hB1
  rw [hCt,Matrix.rank_zero] at hC1
  have h4 : Fintype.card Basis=4 := by decide
  have hB₀ : B≠0 := by
    intro he
    have hEq' : G+C=1 := by simpa [he, show partialTranspose (0:Operator) = 0 from rfl] using hEq
    have h := lowRankNPTTwo_matrix_rank_add_le G C
    rw [hEq',Matrix.rank_one,hGr] at h
    omega
  have hBr : B.rank=1 := by
    have hne : B.rank ≠ 0 := by
      intro hzero
      have hb : LinearMap.range B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hzero
      obtain ⟨D,hD⟩ := lowRankNPTTwo_mul_factor_iff_range_subset.mpr
        (show LinearMap.range B.mulVecLin ≤ LinearMap.range (0:Operator).mulVecLin by rw [hb]; exact bot_le)
      exact hB₀ (by simpa using hD.symm)
    omega
  obtain ⟨β,N,hβ,hN,hNr,hNt,hBN⟩ := lowRankNPTTwo_rank_one_PSD_normalize hB hBr
  have hDual : G+C = (1:ℂ) • (1:Operator) - (β:ℂ) • partialTranspose N := by
    have hBN' : partialTranspose B = (β:ℂ) • partialTranspose N := by
      rw [hBN,lowRankNPTTwo_pt_smul]
      rfl
    rw [one_smul,← hBN']
    rw [← hEq]
    abel
  exact lowRankNPTTwo_rank_one_dual_requires_nonzero_slack hN hNr hNt (by norm_num) hβ hG hGr hDual

#print axioms lowRankNPTTwo_strictSlack_of_KKT


theorem lowRankNPTTwo_all_rank_two_tail
    {ρ : Operator} (hρ : ρ.PosSemidef) (hρtr : ρ.trace=1) (hr : ρ.rank=2) :
    IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  obtain ⟨k₀,hk₀,L,hL₀,hmin₀⟩ := exists_finite_ppt_entropy_minimum hρ
  by_cases he : ∃ k ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k ∧
      (affineState pauliBasis k).rank=ρ.rank
  · obtain ⟨k,hk,hmin,hrk⟩ := he
    have heq : extendedEntropyObjective ρ k = (L : EReal) :=
      (le_antisymm (hmin hk₀) (hmin₀ hk)).trans hL₀
    exact lowRankNPTTwo_integrableOn_inverseTiltedSpeed_tail_of_equal_rank_minimizer
      hρ hk heq hmin hrk
  · apply lowRankNPTTwo_strictComplement_integrableOn_inverseTiltedSpeed_tail hρ
    intro k hk hmin
    have hL : extendedEntropyObjective ρ k = (L : EReal) :=
      (le_antisymm (hmin hk₀) (hmin₀ hk)).trans hL₀
    let A := affineState pauliBasis k
    let hA := positiveSemidefinite_iff_matrix.mp hk.1.1
    let G := dLog (lowRankNPTTwo_augmented A hA) ρ
    by_cases hs : 3 ≤ (Matrix.fromCols ρ (A*ρ)).rank
    · exact Or.inl hs
    · right
      have hs' : (Matrix.fromCols ρ (A*ρ)).rank ≤ ρ.rank := by omega
      obtain ⟨E,hE⟩ := lowRankNPTTwo_support_factor_of_finite hρ hk hL
      have hAr₀ : ρ.rank ≤ A.rank := by
        rw [← hE]; exact Matrix.rank_mul_le_left _ _
      have hAr₂ : A.rank ≠ ρ.rank := fun h => he ⟨k,hk,hmin,h⟩
      have hAr : 3 ≤ A.rank := by omega
      have hGr := lowRankNPTTwo_entropy_G_rank_if_no_span_growth hρ hk hL hs'
      obtain ⟨hG,hGA,B,C,hB,hC,hEq,hBt,hCt⟩ := lowRankNPTTwo_entropy_KKT hρ hρtr hk hL hmin
      have hC₀ := lowRankNPTTwo_strictSlack_of_KKT hA (positiveSemidefinite_iff_matrix.mp hk.2)
        hAr hG (hGr.trans hr) hB hC hEq hBt hCt
      let P := lowRankSupport hρ
      obtain ⟨hP,hPP,D,hD⟩ := lowRank_support_projector_and_factor hρ
      change ρ*D=P at hD
      have hρP : ρ*P=ρ := by
        have h := lowRankNPTTwo_matrix_kills_complement hρ
        change ρ*(1-P)=0 at h
        rwa [Matrix.mul_sub,mul_one,sub_eq_zero,eq_comm] at h
      have hPr : P.rank=2 := by
        have hlow : ρ.rank ≤ P.rank := (congrArg Matrix.rank hρP).symm.le.trans
          (Matrix.rank_mul_le_right ρ P)
        have hhigh : P.rank ≤ ρ.rank := (congrArg Matrix.rank hD).symm.le.trans
          (Matrix.rank_mul_le_left ρ D)
        omega
      have hCP : C*P=0 := by
        rw [← hD,← Matrix.mul_assoc,← hE,← Matrix.mul_assoc,hCt,zero_mul,zero_mul]
      have hPC : P*C=0 := by
        have hp : P.IsHermitian := hP
        simpa only [Matrix.conjTranspose_mul,hC.isHermitian.eq,hp.eq,Matrix.conjTranspose_zero] using
          congrArg Matrix.conjTranspose hCP
      have hPA : A*P=P*A := lowRankNPTTwo_support_commutes_of_factor hA.isHermitian hρ
        (lowRankNPTTwo_factor_of_fromCols_rank hs')
      refine ⟨C,hC,?_,248,by norm_num,?_⟩
      · intro u hu
        let T := logSegment A u
        have hTu : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp
          (logSegment_posDef_psd hA (u := u) (by linarith [hu.1]) (by linarith [hu.2])).isUnit
        have hTP : T*P=P*T := by
          simp only [T,logSegment,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
            mul_one,one_mul,hPA]
        have hD' : (T⁻¹*ρ)*(D*T)=P := by
          rw [Matrix.mul_assoc T⁻¹ ρ (D*T),← Matrix.mul_assoc ρ D T,hD,← hTP,
            ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hTu,one_mul]
        exact lowRankNPTTwo_fromCols_rank_ge_three_of_separated ⟨D*T,hD'⟩ hPr hPP hPC hC₀
      · intro y hy t ht
        have hf (q : Coord) (hq : q ∈ strictDomain pauliBasis) :
            (G*(A-affineState pauliBasis q)).trace.re ≤ entropyObjective ρ q-L :=
          (lowRankNPTTwo_entropy_support_general_finite hρ hk hq hL hmin).2
        have hEq' : G+partialTranspose B+(1:ℝ) • C=(1:ℂ) • (1:Operator) := by simpa using hEq
        simpa using lowRankNPTTwo_dual_leakage hρ hk hL (γ := 1) (by norm_num)
          hB hEq' hGA hf y hy ht

#print axioms lowRankNPTTwo_all_rank_two_tail

end Vienna08
