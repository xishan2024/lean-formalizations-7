module
public import Vienna08.LowRankBellTangentFace
public import Vienna08.LowRankBellGradientQuotient
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
open Matrix Filter Set
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 900000

/-- The mixed entropy Hessian vanishes with one tangential argument on the
actual Bell face interior, in either order. Hence there is no entropy
contribution to the leading tangential stationary equation. -/
theorem lowRankBell_entropy_hessian_tangent_zero {z : Coord}
    (hz : z ∈ lowRankBellLimitFaceInterior) (k : lowRankBellTangential) (w : Coord) :
    (fderiv ℝ lowRank_bellEntropyGrad z) w ((k.1 : lowRankBellRadial.ker) : Coord) = 0 := by
  let K := ((k.1 : lowRankBellRadial.ker) : Coord)
  have hA : positiveDefinite (affineState pauliBasis z) :=
    positiveDefinite_iff_matrix.mpr hz.2.1
  have hC : ContDiffAt ℝ 3 (entropyObjective lowRankBellInput) z :=
    (lowRank_entropyObjective_analyticAt_positive _ hA).contDiffAt
  have hG : ContDiffAt ℝ 1 lowRank_bellEntropyGrad z := hC.fderiv_right (by norm_num)
  have he : ∀ᶠ s : ℝ in 𝓝 0, z+s • K ∈ lowRankBellLimitFaceInterior := by
    have hct : ContinuousAt (fun s : ℝ => s • k) 0 := by fun_prop
    have ht : Tendsto (fun s : ℝ => s • k) (𝓝 0) (𝓝 0) := by simpa using hct.tendsto
    have hh : ∀ᶠ s : ℝ in 𝓝 0, z+(((s • k).1 : lowRankBellRadial.ker) : Coord) ∈ lowRankBellLimitFaceInterior :=
      ht (lowRankBell_face_interior_open_in_tangent hz)
    exact hh
  have hj : (fun s : ℝ => lowRank_bellEntropyGrad (z+s • K)) =ᶠ[𝓝 0]
      (fun _ => lowRank_bellEntropyGrad z) := by
    filter_upwards [he] with s hs
    ext v
    rw [lowRankBell_entropy_face_radial_gradient (positiveDefinite_iff_matrix.mpr hs.2.1) hs.1.2.1,
      lowRankBell_entropy_face_radial_gradient hA hz.1.2.1]
  have hline : HasDerivAt (fun s : ℝ => z+s • K) K 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const K).const_add z
  have hd := (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hd' : HasFDerivAt lowRank_bellEntropyGrad (fderiv ℝ lowRank_bellEntropyGrad z)
      (z+(0:ℝ) • K) := by simpa using hd
  have h := (hd'.comp_hasDerivAt 0 hline).congr_of_eventuallyEq hj.symm
  have hzero := h.deriv.symm.trans (hasDerivAt_const (0:ℝ) (lowRank_bellEntropyGrad z)).deriv
  have hsym := hC.isSymmSndFDerivAt (by norm_num)
  rw [hsym w K,hzero]
  rfl

#print axioms lowRankBell_entropy_hessian_tangent_zero
end Vienna08
