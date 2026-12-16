module
public import Vienna08.LowRankBellCanonicalResidual
public import Vienna08.LowRankBellScaleDerivative
public import Vienna08.LowRankBellTangentialCancellation
public import Vienna08.LowRankBellSchurBilinear

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3800
set_option maxHeartbeats 1800000

theorem lowRankBell_zero_expandedBarrier_reduced (z0 y : Coord) (u : ℝ)
    (k : lowRankBellTangential) (v : lowRankBellTransverse) :
    lowRankBellExpandedBarrier z0 (0,y,u,k,v) =
      lowRankBellReducedBase y (z0+lowRankBellTanDir k) - Real.log u := by
  unfold lowRankBellExpandedBarrier lowRankBellExpand lowRankBellRegularBarrier
    lowRankBellRegularFactor lowRankBellReducedBase
  simp [Function.comp_def,lowRankBellScaledCoordinates]
  ring

theorem lowRankBell_zero_expandedBarrier_grad {z0 y : Coord} {u : ℝ}
    {k : lowRankBellTangential} {v : lowRankBellTransverse}
    (hz : z0+lowRankBellTanDir k ∈ lowRankBellLimitFaceInterior) (hu : 0 < u) :
    let p : LowRankBellSystemInput := (0,y,u,k,v)
    let z := z0+lowRankBellTanDir k
    let D := fderiv ℝ (lowRankBellExpandedBarrier z0) p
    D (0,0,1,0,0) = -u⁻¹ ∧
      (∀ k' : lowRankBellTangential, D (0,0,0,k',0) =
        fderiv ℝ (lowRankBellReducedBase y) z (lowRankBellTanDir k')) ∧
      D (1,0,0,0,0) =
        fderiv ℝ (lowRankBellReducedBase y) z
          (u • lowRankBellRadialVector+lowRankBellTransDir v) + lowRankBellSchurEnergy z v / u := by
  let p : LowRankBellSystemInput := (0,y,u,k,v)
  let z := z0+lowRankBellTanDir k
  let D := fderiv ℝ (lowRankBellExpandedBarrier z0) p
  have hzA : (affineState pauliBasis z).PosDef := hz.2.1
  have hzD := lowRankBell_pt_compression_pd_on_face hz
  have hQ : lowRankBellRegularQ (lowRankBellExpand z0 p) = z := by
    simp [lowRankBellExpand,p,z,lowRankBellScaledCoordinates]
  have hFac : lowRankBellRegularFactor (lowRankBellExpand z0 p) = u := by
    simp [lowRankBellRegularFactor,lowRankBellExpand,p]
  have hC : ContDiffAt ℝ 2 (lowRankBellExpandedBarrier z0) p :=
    (lowRankBell_regularBarrier_contDiffAt (lowRankBellExpand z0 p)
      (by rw [hQ]; exact hzA) (by rw [hQ]; exact hzD) (hFac.symm ▸ hu)).comp
        p (lowRankBell_expand_contDiff z0).contDiffAt
  have hB : HasFDerivAt (lowRankBellExpandedBarrier z0) D p :=
    (hC.differentiableAt (by norm_num)).hasFDerivAt
  have hLine (d : LowRankBellSystemInput) :
      HasDerivAt (fun s : ℝ => lowRankBellExpandedBarrier z0 (p+s • d)) (D d) (0:ℝ) := by
    have hl : HasDerivAt (fun s : ℝ => p+s • d) d 0 := by
      let M := ContinuousLinearMap.toSpanSingleton ℝ d
      have hd : HasFDerivAt (M : ℝ → LowRankBellSystemInput) M 0 :=
        ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := LowRankBellSystemInput) M
      have h := (HasFDerivAt.const_add (𝕜 := ℝ) (E := ℝ) (F := LowRankBellSystemInput) p hd).hasDerivAt
      simpa only [M,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using h
    have hd : HasFDerivAt (lowRankBellExpandedBarrier z0) D (p+(0:ℝ) • d) := by
      simp only [zero_smul,add_zero]
      exact hB
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (E := ℝ) (F := LowRankBellSystemInput)
      (0:ℝ) hd hl
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hEq : (fun s : ℝ => lowRankBellExpandedBarrier z0 (p+s • (0,0,1,0,0))) =
        fun s => lowRankBellReducedBase y z - Real.log (u+s) := by
      funext s
      have he : p+s • ((0,0,1,0,0):LowRankBellSystemInput) = (0,y,u+s,k,v) := by
        ext <;> simp [p,Prod.smul_mk]
      rw [he,lowRankBell_zero_expandedBarrier_reduced]
    have hl := hLine (0,0,1,0,0)
    rw [hEq] at hl
    have hd := (Real.hasDerivAt_log (show u+(0:ℝ) ≠ 0 by simpa using hu.ne')).comp (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).const_add u)
    have h := (hd.const_sub (lowRankBellReducedBase y z)).deriv
    change D (0,0,1,0,0) = -u⁻¹
    simpa only [id_eq,Function.comp_def,add_zero,mul_one] using hl.deriv.symm.trans h
  · intro k'
    let w := lowRankBellTanDir k'
    have hEq : (fun s : ℝ => lowRankBellExpandedBarrier z0 (p+s • (0,0,0,k',0))) =
        fun s => lowRankBellReducedBase y (z+s • w) - Real.log u := by
      funext s
      have he : p+s • ((0,0,0,k',0):LowRankBellSystemInput) = (0,y,u,k+s • k',v) := by
        ext <;> simp [p,Prod.smul_mk]
      rw [he,lowRankBell_zero_expandedBarrier_reduced]
      change lowRankBellReducedBase y (z0+lowRankBellTanCLM (k+s • k')) - _ =
        lowRankBellReducedBase y ((z0+lowRankBellTanCLM k)+s • lowRankBellTanCLM k') - _
      rw [map_add,map_smul,add_assoc]
    have hl := hLine (0,0,0,k',0)
    rw [hEq] at hl
    have hBase := ((lowRankBell_reducedBase_contDiffAt (n := 1) y z hzA hzD).differentiableAt
      (by norm_num)).hasFDerivAt
    have hBase' : HasFDerivAt (lowRankBellReducedBase y) (fderiv ℝ (lowRankBellReducedBase y) z)
        (z+(0:ℝ) • w) := by simpa using hBase
    have hL : HasDerivAt (fun s : ℝ => z+s • w) w 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
    have hd := (HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (E := ℝ) (F := Coord)
      (0:ℝ) hBase' hL).sub_const (Real.log u)
    exact hl.deriv.symm.trans hd.deriv
  · have hEq : (fun s : ℝ => lowRankBellExpandedBarrier z0 (p+s • (1,0,0,0,0))) =
        fun s => lowRankBellRegularBarrier (s,y,z,u,v) := by
      funext s
      have he : p+s • ((1,0,0,0,0):LowRankBellSystemInput) = (s,y,u,k,v) := by
        ext <;> simp [p,Prod.smul_mk]
      rw [he]
      rfl
    have hl := hLine (1,0,0,0,0)
    rw [hEq] at hl
    exact hl.deriv.symm.trans
      (lowRankBell_hasDerivAt_regularBarrier_scale_zero hzA hzD hu.ne' v).deriv

theorem lowRankBell_radial_tangent_limiting_rows {z0 y : Coord} {u : ℝ}
    {k : lowRankBellTangential} {v : lowRankBellTransverse}
    (hz : z0+lowRankBellTanDir k ∈ lowRankBellLimitFaceInterior) (hu : 0 < u) :
    let R := lowRankBellCanonicalResidual z0 (0,y,u,k,v)
    R.1 = 2-u⁻¹ ∧
      ∀ k' : lowRankBellTangential, R.2.1 k' =
        fderiv ℝ (lowRankBellReducedBase y) (z0+lowRankBellTanDir k) (lowRankBellTanDir k') := by
  let z := z0+lowRankBellTanDir k
  have h := lowRankBell_zero_expandedBarrier_grad (y := y) (v := v) hz hu
  have hq := positiveDefinite_iff_matrix.mpr hz.2.1
  have hr := lowRankBell_entropy_face_radial_gradient hq hz.1.2.1 lowRankBellRadialVector
  rw [lowRankBellRadialVector_action.1,mul_one] at hr
  constructor
  · change lowRank_bellEntropyGrad (lowRankBellChart z0 0 (u,k,v)) lowRankBellRadialVector +
      fderiv ℝ (lowRankBellExpandedBarrier z0) (0,y,u,k,v) (0,0,1,0,0) = _
    rw [show lowRankBellChart z0 0 (u,k,v)=z from by simp [lowRankBellChart,lowRankBellScaledCoordinates,z]]
    rw [hr,h.1]
    ring
  · intro k'
    let w := u • lowRankBellRadialVector+lowRankBellTransDir v
    change lowRankBellCanonicalH (0,z,w) (lowRankBellTanDir k') +
      fderiv ℝ (lowRankBellExpandedBarrier z0) (0,y,u,k,v) (0,0,0,k',0) = _
    rw [lowRankBell_canonicalH_spec.2.2 z w hq,
      lowRankBell_entropy_hessian_tangent_zero hz k' w,h.2.1 k',zero_add]

#print axioms lowRankBell_zero_expandedBarrier_grad
#print axioms lowRankBell_radial_tangent_limiting_rows
end Vienna08
