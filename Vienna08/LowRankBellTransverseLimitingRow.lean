module
public import Vienna08.LowRankBellLimitingRows
public import Vienna08.LowRankBellEntropyHessian
public import Vienna08.LowRankBellTriangularIFT

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 2300000

noncomputable section
local instance lowRankBellTransverseLimitingRowScopedInstance1 : NormedAddCommGroup (lowRankBellTransverse →L[ℝ] LowRankBellSystemInput) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTransverse) (F := LowRankBellSystemInput) (σ₁₂ := RingHom.id ℝ)
local instance lowRankBellTransverseLimitingRowScopedInstance2 : NormedSpace ℝ (lowRankBellTransverse →L[ℝ] LowRankBellSystemInput) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTransverse) (F := LowRankBellSystemInput) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

theorem lowRankBell_zero_K_exact {z0 y : Coord} {u : ℝ}
    {k : lowRankBellTangential} {v : lowRankBellTransverse}
    (hz : z0+lowRankBellTanDir k ∈ lowRankBellLimitFaceInterior) (hu : 0 < u) :
    let z := z0+lowRankBellTanDir k
    lowRankBellCanonicalK z0 (0,y,u,k,v) =
      fderiv ℝ (lowRankBellReducedBase y) z ∘L lowRankBellTransCLM +
        u⁻¹ • lowRankBellSchurPolar z v := by
  let z := z0+lowRankBellTanDir k
  let p : LowRankBellSystemInput := (0,y,u,k,v)
  let F := lowRankBellExpandedBarrier z0
  let e : LowRankBellSystemInput := (1,0)
  let V := lowRankBellSystemInTrans
  let W := lowRankBellTransCLM
  let A := fderiv ℝ (lowRankBellReducedBase y) z
  let L := fun w : lowRankBellTransverse => ((0,y,u,k,0):LowRankBellSystemInput) + V w
  have hL0 : L v = p := by
    change ((0+0,y+0,u+0,k+0,0+v) : LowRankBellSystemInput) = _
    simp [p]
  have hQ : lowRankBellRegularQ (lowRankBellExpand z0 p) = z := by
    simp [lowRankBellExpand,p,z,lowRankBellScaledCoordinates]
  have hF0 : lowRankBellRegularFactor (lowRankBellExpand z0 p) = u := by
    simp [lowRankBellRegularFactor,lowRankBellExpand,p]
  have hA : (affineState pauliBasis (lowRankBellRegularQ (lowRankBellExpand z0 p))).PosDef := by
    rw [hQ]; exact hz.2.1
  have hD : (lowRankBellPTCompression (lowRankBellRegularQ (lowRankBellExpand z0 p))).PosDef := by
    rw [hQ]; exact lowRankBell_pt_compression_pd_on_face hz
  have hF : ContDiffAt ℝ 3 F p :=
    (lowRankBell_regularBarrier_contDiffAt (lowRankBellExpand z0 p) hA hD (hF0.symm ▸ hu)).comp
      p (lowRankBell_expand_contDiff z0).contDiffAt
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let R := fderiv ℝ (fderiv ℝ F) p
  let Apply := ContinuousLinearMap.apply ℝ ℝ e
  let Pre := (ContinuousLinearMap.compL ℝ lowRankBellTransverse LowRankBellSystemInput ℝ).flip V
  have hd : HasFDerivAt (fderiv ℝ F) R p := hfd.hasFDerivAt
  have hPre : HasFDerivAt (lowRankBellTransPartial z0) (Pre ∘L R) p := by
    change HasFDerivAt (Pre ∘ fderiv ℝ F) (Pre ∘L R) p
    exact Pre.hasFDerivAt.comp p hd
  have hK : lowRankBellCanonicalK z0 p = (Pre ∘L R) e := by
    rw [lowRankBellCanonicalK,if_pos (show p.1=0 from rfl)]
    change fderiv ℝ (lowRankBellTransPartial z0) p e = _
    rw [hPre.fderiv]
  have hSym := hF.isSymmSndFDerivAt (by norm_num)
  have hLd : HasFDerivAt L V v :=
    HasFDerivAt.const_add (𝕜 := ℝ) (E := lowRankBellTransverse) (F := LowRankBellSystemInput)
      (0,y,u,k,0) (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := lowRankBellTransverse)
        (F := LowRankBellSystemInput) V)
  have hApply : HasFDerivAt (fun w => fderiv ℝ F (L w) e) (Apply ∘L R ∘L V) v := by
    have hd' : HasFDerivAt (fderiv ℝ F) R (L v) := hL0.symm ▸ hd
    have hdL := HasFDerivAt.comp (𝕜 := ℝ) (E := lowRankBellTransverse)
      (F := LowRankBellSystemInput) (G := LowRankBellSystemInput →L[ℝ] ℝ) v hd' hLd
    have hAp : HasFDerivAt (Apply : (LowRankBellSystemInput →L[ℝ] ℝ) → ℝ) Apply
        (fderiv ℝ F (L v)) := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
          (E := LowRankBellSystemInput →L[ℝ] ℝ) (F := ℝ) Apply
    exact HasFDerivAt.comp (𝕜 := ℝ) (E := lowRankBellTransverse)
      (F := LowRankBellSystemInput →L[ℝ] ℝ) (G := ℝ) v hAp hdL
  have he : (fun w : lowRankBellTransverse => fderiv ℝ F (L w) e) =
      fun w => A (u • lowRankBellRadialVector+W w) + u⁻¹ * lowRankBellSchurEnergy z w := by
    funext w
    have hh := (lowRankBell_zero_expandedBarrier_grad (z0 := z0) (y := y) (v := w) hz hu).2.2
    have hLw : L w = (0,y,u,k,w) := by
      change (0+0,y+0,u+0,k+0,0+w) = _
      simp
    rw [hLw]
    change fderiv ℝ (lowRankBellExpandedBarrier z0) (0,y,u,k,w) (1,0,0,0,0) = _
    rw [hh]
    change A (u • lowRankBellRadialVector+W w)+ lowRankBellSchurEnergy z w/u = _
    ring
  rw [he] at hApply
  have hdLin : HasFDerivAt (fun w : lowRankBellTransverse => A (u • lowRankBellRadialVector+W w))
      (A ∘L W) v := by
    have hh : HasFDerivAt (fun w : lowRankBellTransverse => (u • lowRankBellRadialVector)+W w) W v :=
      HasFDerivAt.const_add (𝕜 := ℝ) (E := lowRankBellTransverse) (F := Coord) _
        (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := lowRankBellTransverse) (F := Coord) W)
    exact A.hasFDerivAt.comp v hh
  have hdFull : HasFDerivAt
      (fun w : lowRankBellTransverse => A (u • lowRankBellRadialVector+W w) + u⁻¹ * lowRankBellSchurEnergy z w)
      (A ∘L W + u⁻¹ • lowRankBellSchurPolar z v) v := by
    let S : ℝ →L[ℝ] ℝ := u⁻¹ • ContinuousLinearMap.id ℝ ℝ
    have hS : HasFDerivAt (S : ℝ → ℝ) S (lowRankBellSchurEnergy z v) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := ℝ) S
    have had := HasFDerivAt.comp (𝕜 := ℝ) (E := lowRankBellTransverse) (F := ℝ) (G := ℝ)
      v hS (lowRankBell_schurEnergy_grad z v)
    have hc : HasFDerivAt (fun w => u⁻¹ * lowRankBellSchurEnergy z w)
        (u⁻¹ • lowRankBellSchurPolar z v) v := by
      convert had using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro w
        rfl
    exact HasFDerivAt.add (𝕜 := ℝ) (E := lowRankBellTransverse) (F := ℝ) hdLin hc
  have hR := hApply.fderiv.symm.trans hdFull.fderiv
  change lowRankBellCanonicalK z0 p = _
  rw [hK,← hR]
  apply ContinuousLinearMap.ext
  intro w
  exact hSym e (V w)

noncomputable def lowRankBellTransverseBlock (z : Coord) (u : ℝ) :
    lowRankBellTransverse →L[ℝ] lowRankBellTransverse →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ lowRankBellTransverse Coord ℝ).flip lowRankBellTransCLM).comp
    ((fderiv ℝ lowRank_bellEntropyGrad z).comp lowRankBellTransCLM) +
      u⁻¹ • lowRankBellSchurPolar z

theorem lowRankBell_transverseBlock_invertible {z : Coord} (hz : z ∈ lowRankBellLimitFaceInterior)
    {u : ℝ} (hu : 0 < u) : (lowRankBellTransverseBlock z u).IsInvertible := by
  refine lowRank_positive_dualCLM_invertible (X := lowRankBellTransverse)
    (lowRankBellTransverseBlock z u) ?_
  intro v hv
  have hh := lowRankBell_transverse_actual_quadratic_pos hz (2*u⁻¹)
    (mul_pos (by norm_num) (inv_pos.mpr hu)) v hv
  change 0 < (fderiv ℝ lowRank_bellEntropyGrad z) (lowRankBellTransCLM v) (lowRankBellTransCLM v) +
    u⁻¹ * lowRankBellSchurPolar z v v
  rw [lowRankBell_schurPolar_diag]
  change 0 < (fderiv ℝ lowRank_bellEntropyGrad z) (((v.1 : lowRankBellRadial.ker) : Coord))
      (((v.1 : lowRankBellRadial.ker) : Coord)) + u⁻¹ * (2 * lowRankBellSchurEnergy z v)
  convert hh using 1 <;> ring

theorem lowRankBell_transverse_limiting_row {z0 y : Coord} {u : ℝ}
    {k : lowRankBellTangential} {v : lowRankBellTransverse}
    (hz : z0+lowRankBellTanDir k ∈ lowRankBellLimitFaceInterior) (hu : 0 < u) :
    let z := z0+lowRankBellTanDir k
    (lowRankBellCanonicalResidual z0 (0,y,u,k,v)).2.2 =
      lowRankBellTransverseBlock z u v +
        ((fderiv ℝ lowRank_bellEntropyGrad z) (u • lowRankBellRadialVector) +
          fderiv ℝ (lowRankBellReducedBase y) z) ∘L lowRankBellTransCLM := by
  let z := z0+lowRankBellTanDir k
  let w := u • lowRankBellRadialVector+lowRankBellTransDir v
  change lowRankBellCanonicalH (0,z,w) ∘L lowRankBellTransCLM +
    lowRankBellCanonicalK z0 (0,y,u,k,v) = _
  rw [lowRankBell_canonicalH_spec.2.2 z w (positiveDefinite_iff_matrix.mpr hz.2.1),
    lowRankBell_zero_K_exact hz hu]
  apply ContinuousLinearMap.ext
  intro a
  change (fderiv ℝ lowRank_bellEntropyGrad z) w (lowRankBellTransCLM a) +
    ((fderiv ℝ (lowRankBellReducedBase y) z) (lowRankBellTransCLM a) + u⁻¹*lowRankBellSchurPolar z v a) =
    ((fderiv ℝ lowRank_bellEntropyGrad z) (lowRankBellTransCLM v) (lowRankBellTransCLM a) +
      u⁻¹*lowRankBellSchurPolar z v a) +
      (((fderiv ℝ lowRank_bellEntropyGrad z) (u • lowRankBellRadialVector)) (lowRankBellTransCLM a) +
        (fderiv ℝ (lowRankBellReducedBase y) z) (lowRankBellTransCLM a))
  rw [show w = u • lowRankBellRadialVector+lowRankBellTransCLM v from rfl,map_add,
    ContinuousLinearMap.add_apply]
  ring

#print axioms lowRankBell_transverseBlock_invertible
#print axioms lowRankBell_transverse_limiting_row
end
end Vienna08
