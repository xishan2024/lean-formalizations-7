module
public import Vienna08.LowRankBellPartialDerivative
public import Vienna08.LowRankBellCanonicalResidual
public import Vienna08.LowRankBellFeasibleNeighborhood

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 4200
set_option maxHeartbeats 900000

noncomputable def lowRankBellSystemSwap :
    ((ℝ × Coord) × LowRankBellUnknown) →L[ℝ] LowRankBellSystemInput :=
  let A := ContinuousLinearMap.fst ℝ (ℝ × Coord) LowRankBellUnknown
  let B := ContinuousLinearMap.snd ℝ (ℝ × Coord) LowRankBellUnknown
  ((ContinuousLinearMap.fst ℝ ℝ Coord).comp A).prod
    (((ContinuousLinearMap.snd ℝ ℝ Coord).comp A).prod B)

noncomputable abbrev lowRankBellSystemR (z : Coord) :=
  lowRankBellCanonicalResidual z ∘ lowRankBellSystemSwap

theorem lowRankBell_systemR_contDiffAt {z y : Coord} {u : ℝ}
    {k : lowRankBellTangential} {v : lowRankBellTransverse}
    (hz : z + lowRankBellTanDir k ∈ lowRankBellLimitFaceInterior) (hu : 0 < u) :
    ContDiffAt ℝ 1 (lowRankBellSystemR z) ((0,y),u,k,v) := by
  let p0 : (ℝ × Coord) × LowRankBellUnknown := ((0,y),u,k,v)
  exact (lowRankBell_canonicalResidual_contDiffAt (z0 := z) (x := (y,u,k,v)) hz hu).comp p0
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (ℝ × Coord) × LowRankBellUnknown)
      (F := LowRankBellSystemInput) (n := 1) lowRankBellSystemSwap).contDiffAt

theorem lowRankBell_stationary_partial_derivative {z y : Coord} {u : ℝ}
    {k : lowRankBellTangential} {v : lowRankBellTransverse}
    (hz : z + lowRankBellTanDir k ∈ lowRankBellLimitFaceInterior) (hu : 0 < u) :
    HasFDerivAt (fun x : LowRankBellUnknown => lowRankBellSystemR z ((0,y),x))
      (fderiv ℝ (lowRankBellSystemR z) ((0,y),u,k,v) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × Coord) LowRankBellUnknown) (u,k,v) := by
  have hRc := lowRankBell_systemR_contDiffAt (y := y) (v := v) hz hu
  exact lowRank_hasFDerivAt_fixedLeft (P := ℝ × Coord) (X := LowRankBellUnknown)
    (Y := LowRankBellSystemOutput) (R := lowRankBellSystemR z) (p := (0,y)) (x := (u,k,v))
    (hRc.differentiableAt (by norm_num))

#print axioms lowRankBell_stationary_partial_derivative
end Vienna08
