module
public import Vienna08.LowRankBellCanonicalResidual
public import Vienna08.LowRankBellStationarityBridge
public import Vienna08.LowRankBellFeasibleNeighborhood
public import Vienna08.LowRankBellImplicitBranch

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 2250000

private theorem lowRankBell_pt_compression_pd_of_strict {q : Coord}
    (hq : q ∈ strictDomain pauliBasis) : (lowRankBellPTCompression q).PosDef :=
  (lowRankBell_block_pd (positiveDefinite_iff_matrix.mp hq.2)).submatrix Sum.inr_injective

private theorem lowRankBell_positiveFactor_of_strict {σ : ℝ} (hσ : 0 < σ)
    {z y : Coord} {u : ℝ} {v : lowRankBellTransverse}
    (hz : z ∈ lowRankBellLimitFace)
    (hq : lowRankBellScaledCoordinates z σ u v ∈ strictDomain pauliBasis) :
    0 < lowRankBellRegularFactor (σ,y,z,u,v) := by
  have hD := lowRankBell_pt_compression_pd_of_strict hq
  have h := (Complex.pos_iff.mp (positiveDefinite_iff_matrix.mp hq.2).det_pos).1
  rw [lowRankBell_scaled_det_real hz σ u v hD,← mul_assoc] at h
  exact pos_of_mul_pos_right h (mul_pos (Complex.pos_iff.mp hD.det_pos).1 hσ).le

theorem lowRankBell_canonical_zero_matches {z0 y : Coord} {σ : ℝ} (hσ : 0 < σ)
    {x : LowRankBellUnknown}
    (hz : z0+lowRankBellTanDir x.2.1 ∈ lowRankBellLimitFaceInterior)
    (hq : lowRankBellChart z0 σ x ∈ strictDomain pauliBasis)
    (hR : lowRankBellCanonicalResidual z0 (σ,y,x) = 0) :
    lowRankBellChart z0 σ x =
      inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) y σ⁻¹ := by
  let p : LowRankBellSystemInput := (σ,y,x)
  let F := lowRankBellExpandedBarrier z0
  let B := fun w : LowRankBellUnknown => F (σ,y,w)
  let dF := fderiv ℝ F p
  let z := z0+lowRankBellTanDir x.2.1
  let q := lowRankBellChart z0 σ x
  let w := x.1 • lowRankBellRadialVector + lowRankBellTransDir x.2.2
  let H := lowRankBellCanonicalH (σ,z,w)
  let K := lowRankBellCanonicalK z0 p
  let L := (ContinuousLinearMap.inr ℝ ℝ (Coord × LowRankBellUnknown)).comp
    (ContinuousLinearMap.inr ℝ Coord LowRankBellUnknown)
  let dB := dF ∘L L
  have hE := lowRankBell_expand_contDiff (n := 1) z0
  have hD := lowRankBell_pt_compression_pd_of_strict hq
  have hS := lowRankBell_positiveFactor_of_strict (y := y) hσ hz.1 hq
  have hc : ContDiffAt ℝ 1 F p := (lowRankBell_regularBarrier_contDiffAt
    (lowRankBellExpand z0 p) (positiveDefinite_iff_matrix.mp hq.1) hD hS).comp p hE.contDiffAt
  have hdf : HasFDerivAt F dF p := (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hLin : HasFDerivAt (fun w : LowRankBellUnknown => (σ,y,w)) L x := by
    have hL : HasFDerivAt (L : LowRankBellUnknown → LowRankBellSystemInput) L x :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := LowRankBellUnknown) (F := LowRankBellSystemInput) L
    have hLc := HasFDerivAt.const_add (𝕜 := ℝ) (E := LowRankBellUnknown) (F := LowRankBellSystemInput)
      (σ,y,0) hL
    convert hLc using 1
    funext w
    change _ = (σ+0,y+0,0+w)
    simp
  have hB : HasFDerivAt B dB x :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := LowRankBellUnknown) (F := LowRankBellSystemInput) (G := ℝ)
      x hdf hLin
  have hCN : Continuous (lowRankBellChart z0 σ) := by
    let P := fun w : LowRankBellUnknown => (((σ,y),w) : (ℝ × Coord) × LowRankBellUnknown)
    have hP : Continuous P := by unfold P; fun_prop
    exact (lowRankBell_chart_joint_contDiff (n := 1) z0).continuous.comp hP
  have hQnear : ∀ᶠ a in 𝓝 x, lowRankBellChart z0 σ a ∈ strictDomain pauliBasis :=
    hCN.continuousAt.tendsto (strictPauliDomain_open.mem_nhds hq)
  have hzN : ∀ᶠ a : LowRankBellUnknown in 𝓝 x, z0+lowRankBellTanDir a.2.1 ∈ lowRankBellLimitFaceInterior :=
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto)
      (lowRankBell_tangent_neighborhood_from hz)
  have hlocal : (fun a => tiltedObjective lowRankBellInput σ⁻¹ y (lowRankBellChart z0 σ a)) =ᶠ[𝓝 x]
      (fun a => σ⁻¹ * entropyObjective lowRankBellInput (lowRankBellChart z0 σ a) + B a - Real.log σ) := by
    filter_upwards [hQnear,hzN] with a ha hzA
    exact lowRankBell_regularBarrier_eq_actual hzA.1 hσ y a.1 a.2.2
      (lowRankBell_pt_compression_pd_of_strict ha)
      (lowRankBell_positiveFactor_of_strict hσ hzA.1 ha)
  have hG : (σ,z,w) ∈ lowRankBellGradientDomain :=
    ⟨positiveDefinite_iff_matrix.mpr hz.2.1,hq.1⟩
  have hH := lowRankBell_canonicalH_spec.2.1 (σ,z,w) hG
  have hK' : ∀ v : lowRankBellTransverse, σ * K v = dB (0,0,v) := by
    intro v
    have hh := congrArg (fun f : lowRankBellTransverse →L[ℝ] ℝ => f v)
      (lowRankBell_canonicalK_mul (z0 := z0) (p := p) hσ.ne')
    exact hh
  have hu := congrArg Prod.fst hR
  have ht (k : lowRankBellTangential) := congrArg (fun r : LowRankBellSystemOutput => r.2.1 k) hR
  have hv (v : lowRankBellTransverse) := congrArg (fun r : LowRankBellSystemOutput => r.2.2 v) hR
  exact lowRankBell_actual_optimizer_of_normalized_rows hσ B dB hB hlocal hq H K
    hH hz hK' hu ht hv

#print axioms lowRankBell_canonical_zero_matches
end Vienna08
