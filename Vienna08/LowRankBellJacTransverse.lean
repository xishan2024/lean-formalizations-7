module
public import Vienna08.LowRankBellTransverseLimitingRow
public import Vienna08.LowRankBellFaceHessian
public import Vienna08.LowRankBellThreeBlockJacobian
public import Vienna08.LowRankBellFeasibleNeighborhood

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 4200
set_option maxHeartbeats 750000

theorem lowRankBell_actual_transverse_row {u : ℝ} {v : lowRankBellTransverse} {y z : Coord}
    (hu : 0 < u) (hz0 : z+lowRankBellTanDir (0 : lowRankBellTangential) ∈ lowRankBellLimitFaceInterior)
    {Q : LowRankBellUnknown → LowRankBellSystemOutput} {D : LowRankBellUnknown →L[ℝ] LowRankBellSystemOutput}
    (hQ : HasFDerivAt Q D (u,0,v))
    (hQ0 : ∀ w : lowRankBellTransverse, Q (u,0,w) = lowRankBellCanonicalResidual z (0,y,u,0,w)) :
    ∀ w : lowRankBellTransverse, (D (0,0,w)).2.2 = lowRankBellTransverseBlock z u w := by
  let x0 : LowRankBellUnknown := (u,0,v)
  let C := lowRankBellTransverseBlock z u
  let F := (ContinuousLinearMap.snd ℝ (lowRankBellTangential →L[ℝ] ℝ)
    (lowRankBellTransverse →L[ℝ] ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ
    ((lowRankBellTangential →L[ℝ] ℝ) × (lowRankBellTransverse →L[ℝ] ℝ)))
  let V := (ContinuousLinearMap.inr ℝ ℝ (lowRankBellTangential × lowRankBellTransverse)).comp
    (ContinuousLinearMap.inr ℝ lowRankBellTangential lowRankBellTransverse)
  let g := fun w : lowRankBellTransverse => ((u,0,0):LowRankBellUnknown) + V w
  have hg0 : g v = x0 := by
    change (u+0,0+0,0+v) = _
    simp [x0]
  have hg : HasFDerivAt g V v :=
    HasFDerivAt.const_add (𝕜 := ℝ) (E := lowRankBellTransverse) (F := LowRankBellUnknown)
      (u,0,0) (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := lowRankBellTransverse)
        (F := LowRankBellUnknown) V)
  have hQ' : HasFDerivAt Q D (g v) := hg0.symm ▸ hQ
  have hQG := HasFDerivAt.comp (𝕜 := ℝ) (E := lowRankBellTransverse) (F := LowRankBellUnknown)
    (G := LowRankBellSystemOutput) v hQ' hg
  have hd : HasFDerivAt (fun w => (Q (g w)).2.2) (F ∘L D ∘L V) v :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := lowRankBellTransverse) (F := LowRankBellSystemOutput)
      (G := lowRankBellTransverse →L[ℝ] ℝ) v F.hasFDerivAt hQG
  let d := ((fderiv ℝ lowRank_bellEntropyGrad z) (u • lowRankBellRadialVector) +
    fderiv ℝ (lowRankBellReducedBase y) z) ∘L lowRankBellTransCLM
  have hEq : (fun w => (Q (g w)).2.2) = (fun w => C w+d) := by
    funext w
    have hg' : g w = (u,0,w) := by change (u+0,0+0,0+w) = _; simp
    rw [hg',hQ0]
    have he := lowRankBell_transverse_limiting_row (z0 := z) (y := y) (v := w) hz0 hu
    have h0 : z+lowRankBellTanDir (0 : lowRankBellTangential)=z := by
      rw [show lowRankBellTanDir (0 : lowRankBellTangential) = 0 from rfl,add_zero]
    rw [h0] at he
    exact he
  rw [hEq] at hd
  have hC : HasFDerivAt (fun w => C w+d) C v :=
    HasFDerivAt.add_const (𝕜 := ℝ) (E := lowRankBellTransverse)
      (F := lowRankBellTransverse →L[ℝ] ℝ) d
      (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := lowRankBellTransverse)
        (F := lowRankBellTransverse →L[ℝ] ℝ) C)
  have he := hd.fderiv.symm.trans hC.fderiv
  intro w
  exact congrArg (fun m : lowRankBellTransverse →L[ℝ] (lowRankBellTransverse →L[ℝ] ℝ) => m w) he

#print axioms lowRankBell_actual_transverse_row
end Vienna08
