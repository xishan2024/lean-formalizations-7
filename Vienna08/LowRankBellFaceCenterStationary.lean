module
public import Vienna08.LowRankBellFaceHessian
public import Vienna08.LowRankBellStationaryCoordinates

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxHeartbeats 1250000

theorem lowRankBell_reducedFace_gradient_zero {y z : Coord}
    (hz : z ∈ lowRankBellLimitFaceInterior)
    (hmin : IsMinOn (lowRankBellFaceBarrier y) lowRankBellLimitFaceInterior z)
    (k : lowRankBellTangential) :
    fderiv ℝ (lowRankBellReducedBase y) z (lowRankBellTanDir k) = 0 := by
  let w := lowRankBellTanDir k
  let L := fun t : ℝ => z+t • w
  have ht : Tendsto (fun t : ℝ => t • k) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => t • k) 0 := by fun_prop
    simpa using h.tendsto
  have hLn : ∀ᶠ t : ℝ in 𝓝 0, L t ∈ lowRankBellLimitFaceInterior :=
    ht (lowRankBell_face_interior_open_in_tangent hz)
  have he {q : Coord} (hq : q ∈ lowRankBellLimitFaceInterior) :
      lowRankBellFaceBarrier y q = lowRankBellReducedBase y q := by
    unfold lowRankBellFaceBarrier lowRankBellReducedBase
    rw [lowRankBell_compression_det_eq_completed hq.1]
    rfl
  have hlocal : IsLocalMin (lowRankBellReducedBase y ∘ L) 0 := by
    filter_upwards [hLn] with t ht
    change lowRankBellReducedBase y (z+0 • w) ≤ lowRankBellReducedBase y (L t)
    rw [zero_smul,add_zero,← he hz,← he ht]
    exact hmin ht
  have hd := ((lowRankBell_reducedBase_contDiffAt (n := 1) y z hz.2.1
    (lowRankBell_pt_compression_pd_on_face hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hL : HasDerivAt L w 0 := by
    simpa only [L,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
  have h0 : L 0 = z := by simp [L]
  have hd' : HasFDerivAt (lowRankBellReducedBase y)
      (fderiv ℝ (lowRankBellReducedBase y) z) (L 0) := h0.symm ▸ hd
  have de := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (E := ℝ) (F := Coord) (0:ℝ) hd' hL
  exact de.deriv.symm.trans hlocal.deriv_eq_zero

#print axioms lowRankBell_reducedFace_gradient_zero
end Vienna08
