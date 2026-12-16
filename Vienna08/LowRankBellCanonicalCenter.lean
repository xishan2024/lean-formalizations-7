module
public import Vienna08.LowRankBellTransverseLimitingRow
public import Vienna08.LowRankBellFaceCenterStationary

@[expose] public section
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace Vienna08
set_option maxHeartbeats 1600000

theorem lowRankBell_exists_canonical_zero (y : Coord) :
    ∃ z ∈ lowRankBellLimitFaceInterior, ∃ v : lowRankBellTransverse,
      IsMinOn (lowRankBellFaceBarrier y) lowRankBellLimitFaceInterior z ∧
      lowRankBellCanonicalResidual z (0,y,1/2,0,v) = 0 := by
  obtain ⟨z,hz,hm⟩ := lowRankBell_exists_faceBarrier_minimizer y
  let a : ℝ := 1/2
  let N := lowRankBellTransverseBlock z a
  let d := ((fderiv ℝ lowRank_bellEntropyGrad z) (a • lowRankBellRadialVector) +
      fderiv ℝ (lowRankBellReducedBase y) z) ∘L lowRankBellTransCLM
  have ha : 0 < a := by norm_num [a]
  have hN := lowRankBell_transverseBlock_invertible hz ha
  obtain ⟨v,hv⟩ := hN.surjective (-d)
  refine ⟨z,hz,v,hm,?_⟩
  have hz' : z+lowRankBellTanDir (0 : lowRankBellTangential) ∈ lowRankBellLimitFaceInterior := by
    rw [show lowRankBellTanDir (0 : lowRankBellTangential) = 0 from rfl,add_zero]
    exact hz
  have hrt := lowRankBell_radial_tangent_limiting_rows (z0 := z) (y := y) (v := v) hz' ha
  have hv' := lowRankBell_transverse_limiting_row (z0 := z) (y := y) (v := v) hz' ha
  have h0 : z+lowRankBellTanDir (0 : lowRankBellTangential)=z := by
    rw [show lowRankBellTanDir (0 : lowRankBellTangential) = 0 from rfl,add_zero]
  apply Prod.ext
  · change (lowRankBellCanonicalResidual z (0,y,a,0,v)).1 = 0
    rw [hrt.1]
    norm_num [a]
  · apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro k
      change (lowRankBellCanonicalResidual z (0,y,a,0,v)).2.1 k = 0
      rw [hrt.2 k,h0]
      exact lowRankBell_reducedFace_gradient_zero hz hm k
    · change (lowRankBellCanonicalResidual z (0,y,a,0,v)).2.2 = 0
      rw [hv',h0]
      change N v+d=0
      rw [hv,neg_add_cancel]

#print axioms lowRankBell_exists_canonical_zero
end Vienna08
