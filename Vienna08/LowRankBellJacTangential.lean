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

noncomputable def lowRankBellActualTangentBlock (y z : Coord) :
    lowRankBellTangential →L[ℝ] lowRankBellTangential →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ lowRankBellTangential Coord ℝ).flip lowRankBellTanCLM).comp
    ((fderiv ℝ (fderiv ℝ (lowRankBellReducedBase y)) z).comp lowRankBellTanCLM)

theorem lowRankBell_actual_tangent_row {y z : Coord} {u : ℝ} {v : lowRankBellTransverse}
    {Q : LowRankBellUnknown → LowRankBellSystemOutput} {D : LowRankBellUnknown →L[ℝ] LowRankBellSystemOutput}
    (hz : z ∈ lowRankBellLimitFaceInterior)
    (hQ : HasFDerivAt Q D (u,0,v))
    (hRow : ∀ᶠ x : LowRankBellUnknown in 𝓝 (u,0,v), ∀ k' : lowRankBellTangential,
      (Q x).2.1 k' = fderiv ℝ (lowRankBellReducedBase y) (z+lowRankBellTanDir x.2.1) (lowRankBellTanDir k')) :
    ∀ (b : lowRankBellTangential) (c : lowRankBellTransverse),
      (D (0,b,c)).2.1 = lowRankBellActualTangentBlock y z b := by
  let x0 : LowRankBellUnknown := (u,0,v)
  let I := lowRankBellTanCLM
  let M := fderiv ℝ (fderiv ℝ (lowRankBellReducedBase y)) z
  let P := (ContinuousLinearMap.compL ℝ lowRankBellTangential Coord ℝ).flip I
  let F := (ContinuousLinearMap.fst ℝ (lowRankBellTangential →L[ℝ] ℝ)
    (lowRankBellTransverse →L[ℝ] ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ
    ((lowRankBellTangential →L[ℝ] ℝ) × (lowRankBellTransverse →L[ℝ] ℝ)))
  let J := (ContinuousLinearMap.fst ℝ lowRankBellTangential lowRankBellTransverse).comp
    (ContinuousLinearMap.snd ℝ ℝ (lowRankBellTangential × lowRankBellTransverse))
  let K := fun x : LowRankBellUnknown => z+I (J x)
  have hK0 : K x0 = z := by simp [K,J,I,x0,lowRankBellTanCLM]
  let IJ : LowRankBellUnknown →L[ℝ] Coord := I.comp J
  have hIJ : HasFDerivAt (IJ : LowRankBellUnknown → Coord) IJ x0 :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := LowRankBellUnknown) (F := Coord) IJ
  have hK : HasFDerivAt K (I.comp J) x0 := by
    change HasFDerivAt (fun x : LowRankBellUnknown => z+IJ x) IJ x0
    exact HasFDerivAt.const_add (𝕜 := ℝ) (E := LowRankBellUnknown) (F := Coord) z hIJ
  have hX : ContDiffAt ℝ 2 (lowRankBellReducedBase y) z :=
    lowRankBell_reducedBase_contDiffAt y z hz.2.1 (lowRankBell_pt_compression_pd_on_face hz)
  have hX' : ContDiffAt ℝ 1 (fderiv ℝ (lowRankBellReducedBase y)) z :=
    hX.fderiv_right (by norm_num)
  have hM : HasFDerivAt (fderiv ℝ (lowRankBellReducedBase y)) M (K x0) :=
    hK0.symm ▸ (hX'.differentiableAt (by norm_num)).hasFDerivAt
  have hB : HasFDerivAt (fun x => fderiv ℝ (lowRankBellReducedBase y) (K x) ∘L I)
      (P ∘L M ∘L I ∘L J) x0 := by
    exact P.hasFDerivAt.comp x0 (hM.comp x0 hK)
  have heq : (fun x => (Q x).2.1) =ᶠ[𝓝 x0]
      (fun x => fderiv ℝ (lowRankBellReducedBase y) (K x) ∘L I) := by
    filter_upwards [hRow] with x hx
    apply ContinuousLinearMap.ext
    intro k
    exact hx k
  have hd₂ : HasFDerivAt (fun x => (Q x).2.1) (F ∘L D) x0 := F.hasFDerivAt.comp x0 hQ
  have he := hd₂.fderiv.symm.trans (hB.congr_of_eventuallyEq heq).fderiv
  intro b c
  exact congrArg (fun m : LowRankBellUnknown →L[ℝ] (lowRankBellTangential →L[ℝ] ℝ) => m (0,b,c)) he

#print axioms lowRankBell_actual_tangent_row
end Vienna08
