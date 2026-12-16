module
public import Vienna08.LowRankBellComparator

@[expose] public section
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

noncomputable def lowRankBellLimitFace : Set Coord :=
  {q ∈ pptPauliDomain | affineState pauliBasis q * lowRankBellInput = (1/2 : ℂ) • lowRankBellInput ∧
    partialTranspose (affineState pauliBasis q) * lowRankBellAntisymmetricProj = 0}

noncomputable def lowRankBellLimitFaceInterior : Set Coord :=
  {q ∈ lowRankBellLimitFace | (affineState pauliBasis q).PosDef ∧
    (partialTranspose (affineState pauliBasis q) + lowRankBellAntisymmetricProj).PosDef}

noncomputable def lowRankBellFaceBarrier (y q : Coord) : ℝ :=
  -logDet (affineState pauliBasis q) -
    logDet (partialTranspose (affineState pauliBasis q) + lowRankBellAntisymmetricProj) -
      dot y q

private theorem lowRank_continuous_bellPTAff :
    Continuous (fun q : Coord => partialTranspose (affineState pauliBasis q)) := by
  apply continuous_matrix
  intro i j
  exact continuous_affineState_entry pauliBasis (i.1,j.2) (j.1,i.2)

theorem lowRankBellLimitFace_compact : IsCompact lowRankBellLimitFace := by
  have hAff : Continuous (affineState pauliBasis) :=
    continuous_matrix (continuous_affineState_entry pauliBasis)
  exact pptPauliDomain_compact.inter_right
    ((isClosed_eq (hAff.mul continuous_const) continuous_const).inter
      (isClosed_eq (lowRank_continuous_bellPTAff.mul continuous_const) continuous_const))

theorem lowRankBellLimitFaceInterior_nonempty : lowRankBellLimitFaceInterior.Nonempty := by
  let A := lowRankBellReg 0
  let P := lowRankBellInput
  let Q := lowRankBellAntisymmetricProj
  have hAeq : A = (1/6 : ℂ) • (1 : Operator) + (1/3 : ℂ) • P := by
    norm_num [A,P,lowRankBellReg]
  have hQPSD : Q.PosSemidef := lowRankBellAntisymmetricProj_psd
  have hPPSD : P.PosSemidef := lowRankSchmidtPure_psd _ _
  have hQQ : Q*Q=Q := lowRankBellAntisymmetric_idem
  have hPP : P*P=P := lowRankBellInput_idem
  have hAPD : A.PosDef := by
    rw [hAeq]
    exact ((Matrix.PosDef.one : (1 : Operator).PosDef).smul
      (show 0 < (1/6 : ℂ) by norm_num [Complex.pos_iff])).add_posSemidef
        (hPPSD.smul (show 0 ≤ (1/3 : ℂ) by norm_num [Complex.nonneg_iff]))
  have hPT : partialTranspose A = (1/3 : ℂ) • (1 : Operator) - (1/3 : ℂ) • Q := by
    dsimp [A]
    rw [lowRankBellReg_pt]
    norm_num [Q]
  have hb : ((1 : Operator)-Q).PosSemidef := by
    have hH : ((1 : Operator)-Q).IsHermitian := Matrix.isHermitian_one.sub hQPSD.isHermitian
    have hH' : ((1 : Operator)-Q) * (1-Q) = 1-Q := by
      simp only [sub_mul,mul_sub,mul_one,one_mul,hQQ]
      abel
    have hh := Matrix.posSemidef_conjTranspose_mul_self ((1 : Operator)-Q)
    rw [hH.eq,hH'] at hh
    exact hh
  have hB : (partialTranspose A).PosSemidef := by
    rw [hPT, ← smul_sub]
    exact hb.smul (show 0 ≤ (1/3 : ℂ) by norm_num [Complex.nonneg_iff])
  have hB' : (partialTranspose A+Q).PosDef := by
    have h := ((Matrix.PosDef.one : (1 : Operator).PosDef).smul
      (show 0 < (1/3 : ℂ) by norm_num [Complex.pos_iff])).add_posSemidef
        (hQPSD.smul (show 0 ≤ (2/3 : ℂ) by norm_num [Complex.nonneg_iff]))
    have hB'' : partialTranspose A+Q = (1/3 : ℂ) • (1 : Operator) + (2/3 : ℂ) • Q := by
      rw [hPT]
      module
    exact hB''.symm ▸ h
  let q := pauliCoordinates A
  have htr : A.trace = 1 := lowRankBellReg_trace 0
  have hq : affineState pauliBasis q = A := affinePauli_reconstruct
    (hermitian_iff_matrix.mpr hAPD.isHermitian) htr
  have hppt : isPPT A := ⟨⟨positiveSemidefinite_iff_matrix.mpr hAPD.posSemidef,htr⟩,
    positiveSemidefinite_iff_matrix.mpr hB⟩
  refine ⟨q,⟨?_,?_,?_⟩,?_,?_⟩
  · change isPPT (affineState pauliBasis q)
    rw [hq]
    exact hppt
  · rw [hq,hAeq,add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,hPP,← add_smul]
    norm_num
  · rw [hq,hPT,sub_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,hQQ,sub_self]
  · rwa [hq]
  · rwa [hq]

theorem lowRankBell_exists_faceBarrier_minimizer (y : Coord) :
    ∃ q ∈ lowRankBellLimitFaceInterior,
      IsMinOn (lowRankBellFaceBarrier y) lowRankBellLimitFaceInterior q := by
  let A := affineState pauliBasis
  let B := fun q => partialTranspose (A q) + lowRankBellAntisymmetricProj
  let f := fun q => (A q).det.re * (B q).det.re * Real.exp (dot y q)
  have hA : Continuous A := continuous_matrix (continuous_affineState_entry pauliBasis)
  have hB : Continuous B := lowRank_continuous_bellPTAff.add continuous_const
  have hf : Continuous f :=
    ((Complex.continuous_re.comp hA.matrix_det).mul (Complex.continuous_re.comp hB.matrix_det)).mul
      (Real.continuous_exp.comp (continuous_dot_left_fixed y))
  obtain ⟨q₀,hq₀⟩ := lowRankBellLimitFaceInterior_nonempty
  obtain ⟨q,hq,hmax⟩ := lowRankBellLimitFace_compact.exists_isMaxOn ⟨q₀,hq₀.1⟩ hf.continuousOn
  have hpos : 0 < f q₀ := by
    exact mul_pos (mul_pos (Complex.pos_iff.mp hq₀.2.1.det_pos).1
      (Complex.pos_iff.mp hq₀.2.2.det_pos).1) (Real.exp_pos _)
  have hqpos : 0 < f q := hpos.trans_le (hmax hq₀.1)
  have hAQ := positiveSemidefinite_iff_matrix.mp hq.1.1.1
  have hBQ := (positiveSemidefinite_iff_matrix.mp hq.1.2).add lowRankBellAntisymmetricProj_psd
  have hAQ' : (A q).PosDef := hAQ.posDef_iff_det_ne_zero.mpr (by
    intro he
    dsimp [f] at hqpos
    rw [he,Complex.zero_re,zero_mul,zero_mul] at hqpos
    exact (lt_irrefl _ hqpos))
  have hBQ' : (B q).PosDef := hBQ.posDef_iff_det_ne_zero.mpr (by
    intro he
    dsimp [f] at hqpos
    change (A q).det.re * (B q).det.re * Real.exp (dot y q) > 0 at hqpos
    rw [he,Complex.zero_re,mul_zero,zero_mul] at hqpos
    exact (lt_irrefl _ hqpos))
  refine ⟨q,⟨hq,hAQ',hBQ'⟩,?_⟩
  intro r hr
  have hpa : 0 < (A r).det.re := (Complex.pos_iff.mp hr.2.1.det_pos).1
  have hpb : 0 < (B r).det.re := (Complex.pos_iff.mp hr.2.2.det_pos).1
  have hqa : 0 < (A q).det.re := (Complex.pos_iff.mp hAQ'.det_pos).1
  have hqb : 0 < (B q).det.re := (Complex.pos_iff.mp hBQ'.det_pos).1
  have h := Real.log_le_log (mul_pos (mul_pos hpa hpb) (Real.exp_pos _)) (hmax hr.1)
  change Real.log ((A r).det.re*(B r).det.re*Real.exp (dot y r)) ≤
    Real.log ((A q).det.re*(B q).det.re*Real.exp (dot y q)) at h
  rw [Real.log_mul (mul_pos hpa hpb).ne' (Real.exp_pos _).ne',
    Real.log_mul (mul_pos hqa hqb).ne' (Real.exp_pos _).ne',
    Real.log_mul hpa.ne' hpb.ne', Real.log_mul hqa.ne' hqb.ne',
    Real.log_exp,Real.log_exp] at h
  change -Real.log (A q).det.re - Real.log (B q).det.re - dot y q ≤
    -Real.log (A r).det.re - Real.log (B r).det.re - dot y r
  linarith only [h]

#print axioms lowRankBell_exists_faceBarrier_minimizer
end Vienna08
