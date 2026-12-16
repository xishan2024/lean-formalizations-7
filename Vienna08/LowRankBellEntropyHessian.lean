module
public import Vienna08.LowRankBellGradientQuotient
public import Vienna08.LowRankBellNormalPositivity
public import Vienna08.LowRankBellSchurEnergy

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxHeartbeats 1400000

/-- Exact identification of the actual differential Hessian with the
already checked resolvent trace curvature. -/
theorem lowRankBell_entropy_hessian_diag {z : Coord}
    (hz : z ∈ positivePauliDomain) (v : Coord) :
    (fderiv ℝ lowRank_bellEntropyGrad z) v v =
      traceLogCurvature lowRankBellInput (affineState pauliBasis z) (chartDirection pauliBasis v) := by
  let f := entropyObjective lowRankBellInput
  let A := affineState pauliBasis z
  let W := chartDirection pauliBasis v
  let L := fun t : ℝ => z+t • v
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hz
  have hLc : Continuous L := by unfold L; fun_prop
  have hL0 : L 0 = z := by simp [L]
  have hLn : ∀ᶠ t : ℝ in 𝓝 0, L t ∈ positivePauliDomain :=
    (hL0 ▸ hLc.continuousAt.tendsto) (positivePauliDomain_open.mem_nhds hz)
  have hMn : ∀ᶠ t : ℝ in 𝓝 0, (A+t • W).PosDef := by
    filter_upwards [hLn] with t ht
    have hh := positiveDefinite_iff_matrix.mp ht
    change (affineState pauliBasis (z+t • v)).PosDef at hh
    rwa [affineState_add_direction] at hh
  have hline {t : ℝ} : HasDerivAt L v t := by
    simpa only [L,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
  have hG : DifferentiableAt ℝ lowRank_bellEntropyGrad z :=
    ((lowRank_entropyObjective_analyticAt_positive _ hz).contDiffAt (n := 2)
      |>.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG' : HasFDerivAt lowRank_bellEntropyGrad (fderiv ℝ lowRank_bellEntropyGrad z) (L 0) :=
    hL0.symm ▸ hG.hasFDerivAt
  have he := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (E := Coord →L[ℝ] ℝ) (F := Coord)
    (0:ℝ) hG' hline
  have hGrad : HasDerivAt (fun t => lowRank_bellEntropyGrad (L t) v)
      ((fderiv ℝ lowRank_bellEntropyGrad z) v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0:ℝ) he
  have hDeriv : (fun t => lowRank_bellEntropyGrad (L t) v) =ᶠ[𝓝 0]
      deriv (fun t => -traceLog lowRankBellInput (A+t • W)) := by
    filter_upwards [hLn] with t ht
    have hD := (lowRank_entropyObjective_analyticAt_positive lowRankBellInput ht).differentiableAt.hasFDerivAt
    have hd := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (E := ℝ) (F := Coord) t hD hline
    have hEq : f ∘ L = fun t => -traceLog lowRankBellInput (A+t • W) := by
      funext t
      unfold f L entropyObjective A W
      rw [Function.comp_apply,affineState_add_direction]
    rw [← hEq]
    exact hd.deriv.symm
  have hd := hGrad.congr_of_eventuallyEq hDeriv.symm
  exact hd.deriv.symm.trans (hasDerivAt_deriv_negTraceLog_line (ρ := lowRankBellInput) hA hMn).deriv

theorem lowRankBell_transverse_actual_quadratic_pos {z : Coord} (hz : z ∈ lowRankBellLimitFaceInterior)
    (c : ℝ) (hc : 0 < c) (v : lowRankBellTransverse) (hv : v ≠ 0) :
    let w := ((v.1 : lowRankBellRadial.ker) : Coord)
    0 < (fderiv ℝ lowRank_bellEntropyGrad z) w w + c * lowRankBellSchurEnergy z v := by
  let A := affineState pauliBasis z
  let w := ((v.1 : lowRankBellRadial.ker) : Coord)
  let W := chartDirection pauliBasis w
  let P := lowRankBellInput
  let Q := lowRankBellAntisymmetricProj
  have hP : P.PosSemidef := lowRankSchmidtPure_psd _ _
  have hA : A.PosDef := hz.2.1
  have hW : W.IsHermitian := chartDirection_isHermitian w
  have hAP : A*P = (((1/2:ℝ):ℂ)) • P := by
    norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    exact hz.1.2.1
  have h0 := traceLogCurvature_nonneg hP hA hW
  have hn := lowRankBell_schurEnergy_nonneg_and_zero (lowRankBell_pt_compression_pd_on_face hz) v
  change 0 < (fderiv ℝ lowRank_bellEntropyGrad z) w w + c * lowRankBellSchurEnergy z v
  rw [lowRankBell_entropy_hessian_diag (positiveDefinite_iff_matrix.mpr hA) w]
  by_cases hWP : W*P=0
  · have hE : 0 < lowRankBellSchurEnergy z v := by
      refine lt_of_le_of_ne hn.1 ?_
      intro he
      have hB := hn.2.mp he.symm
      have hCross : (1-Q)*partialTranspose W*Q=0 := (lowRankBell_block_cross_zero_iff _).mpr hB
      apply hv
      apply lowRankBellTransverse_cross_injective
      simp only [Submodule.coe_zero,map_zero]
      change ((1-P)*W*P,(1-Q)*partialTranspose W*Q) = (0,0)
      rw [Matrix.mul_assoc (1-P),hWP,mul_zero,hCross]
    exact add_pos_of_nonneg_of_pos h0 (mul_pos hc hE)
  · have hE : 0 < traceLogCurvature P A W := by
      refine lt_of_le_of_ne h0 ?_
      intro he
      exact hWP ((lowRank_entropy_curvature_zero_iff_annihilates_eigenprojection hP hA hW
        (show 0 < (1/2:ℝ) by norm_num) hAP).mp he.symm)
    exact add_pos_of_pos_of_nonneg hE (mul_nonneg hc.le hn.1)

#print axioms lowRankBell_entropy_hessian_diag
#print axioms lowRankBell_transverse_actual_quadratic_pos
end Vienna08
