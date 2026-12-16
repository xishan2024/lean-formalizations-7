module
public import Vienna08.LowRankBellCoordinates
public import Vienna08.LowRankBellEntropyNormal

@[expose] public section
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 900000

theorem lowRank_projector_normal_energy_pos {Q W R : Operator}
    (hQ : Q.IsHermitian) (hQQ : Q*Q=Q) (hW : W.IsHermitian) (hR : R.PosDef)
    (hne : W*Q ≠ 0) :
    0 < (R * (W*Q*W)).trace.re := by
  let B := Q*W
  have hB : B ≠ 0 := by
    intro h
    apply hne
    have h' := congrArg Matrix.conjTranspose h
    change (Q*W)ᴴ = 0ᴴ at h'
    simpa only [Matrix.conjTranspose_mul,hQ.eq,hW.eq,Matrix.conjTranspose_zero] using h'
  have he : Bᴴ * B = W*Q*W := by
    dsimp [B]
    rw [Matrix.conjTranspose_mul,hW.eq,hQ.eq]
    calc
      _ = W*(Q*Q)*W := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQQ]
  have hps : (W*Q*W).PosSemidef := he ▸ Matrix.posSemidef_conjTranspose_mul_self B
  have hn : W*Q*W ≠ 0 := by
    intro h
    apply hB
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [he,h,Matrix.trace_zero]
  exact trace_mul_pd_pos hR hps hn

/-- The transverse Hessian sum combines the entropy-normal part and the
Schur-complement cross term. Each can vanish separately, but not both on a
nonzero direction in the chosen transverse complement. -/
theorem lowRankBell_transverse_energy_pos {q : Coord} (hq : q ∈ lowRankBellLimitFaceInterior)
    (w : lowRankBellTransverse) (hw : w ≠ 0) :
    let A := affineState pauliBasis q
    let W := chartDirection pauliBasis ((w.1 : lowRankBellRadial.ker) : Coord)
    let R := (partialTranspose A+lowRankBellAntisymmetricProj)⁻¹
    0 < traceLogCurvature lowRankBellInput A W +
      (R*(partialTranspose W*lowRankBellAntisymmetricProj*partialTranspose W)).trace.re := by
  let A := affineState pauliBasis q
  let W := chartDirection pauliBasis ((w.1 : lowRankBellRadial.ker) : Coord)
  let Q := lowRankBellAntisymmetricProj
  let P := lowRankBellInput
  let V := partialTranspose W
  let R := (partialTranspose A+Q)⁻¹
  have hA : A.PosDef := hq.2.1
  have hW : W.IsHermitian := chartDirection_isHermitian _
  have hV : V.IsHermitian := hermitian_iff_matrix.mp
    (partialTranspose_preserves_hermitian (hermitian_iff_matrix.mpr hW))
  have hR : R.PosDef := hq.2.2.inv
  have hP : P.PosSemidef := lowRankSchmidtPure_psd (1/2) (1/2)
  have hQ : Q.IsHermitian := lowRankBellAntisymmetricProj_psd.isHermitian
  have hQQ : Q*Q=Q := lowRankBellAntisymmetric_idem
  have hAP : A*P = (1/2 : ℂ) • P := hq.1.2.1
  change 0 < traceLogCurvature P A W + (R*(V*Q*V)).trace.re
  have hN := traceLogCurvature_nonneg hP hA hW
  have hE : 0 ≤ (R*(V*Q*V)).trace.re := by
    have hps : (V*Q*V).PosSemidef := by
      simpa only [hV.eq,Matrix.mul_assoc] using
        lowRankBellAntisymmetricProj_psd.conjTranspose_mul_mul_same V
    exact (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hR.posSemidef hps)).1
  by_cases he : W*P=0
  · have hv : V*Q≠0 := by
      intro hzero
      apply hw
      apply lowRankBellTransverse_cross_injective
      simp only [Submodule.coe_zero, map_zero]
      change ((1-P)*W*P,(1-Q)*V*Q) = 0
      rw [Matrix.mul_assoc (1-P),Matrix.mul_assoc (1-Q),he,hzero,mul_zero,mul_zero]
      rfl
    exact add_pos_of_nonneg_of_pos hN (lowRank_projector_normal_energy_pos hQ hQQ hV hR hv)
  · have hp : 0 < traceLogCurvature P A W := by
      refine lt_of_le_of_ne hN ?_
      intro hz
      exact he ((lowRank_entropy_curvature_zero_iff_annihilates_eigenprojection hP hA hW
        (show 0 < (1/2 : ℝ) by norm_num) (by norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; exact hAP)).mp hz.symm)
    exact add_pos_of_pos_of_nonneg hp hE

#print axioms lowRankBell_transverse_energy_pos
end Vienna08
