module
public import Vienna08.LowRankBellStationaryCoordinates
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1350000

theorem lowRankBell_chart_joint_contDiff {n : WithTop ℕ∞} (z0 : Coord) :
    ContDiff ℝ n (fun p : (ℝ × Coord) × LowRankBellUnknown =>
      lowRankBellChart z0 p.1.1 p.2) := by
  let I : lowRankBellTangential →L[ℝ] Coord := lowRankBellRadial.ker.subtypeL.comp lowRankBellTangential.subtypeL
  let J : lowRankBellTransverse →L[ℝ] Coord := lowRankBellRadial.ker.subtypeL.comp lowRankBellTransverse.subtypeL
  have hcI : ContDiff ℝ n (I : lowRankBellTangential → Coord) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := lowRankBellTangential) (F := Coord) (n := n) I
  have hcJ : ContDiff ℝ n (J : lowRankBellTransverse → Coord) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := lowRankBellTransverse) (F := Coord) (n := n) J
  have hT : ContDiff ℝ n (fun p : (ℝ × Coord) × LowRankBellUnknown => lowRankBellTanDir p.2.2.1) :=
    hcI.comp (by fun_prop : ContDiff ℝ n (fun p : (ℝ × Coord) × LowRankBellUnknown => p.2.2.1))
  have hV : ContDiff ℝ n (fun p : (ℝ × Coord) × LowRankBellUnknown => lowRankBellTransDir p.2.2.2) :=
    hcJ.comp (by fun_prop : ContDiff ℝ n (fun p : (ℝ × Coord) × LowRankBellUnknown => p.2.2.2))
  unfold lowRankBellChart lowRankBellScaledCoordinates
  exact ((contDiff_const.add hT).add
    ((by fun_prop : ContDiff ℝ n (fun p : (ℝ × Coord) × LowRankBellUnknown => p.1.1)).smul
      (((by fun_prop : ContDiff ℝ n (fun p : (ℝ × Coord) × LowRankBellUnknown => p.2.1)).smul
        contDiff_const).add hV)))

/-- Once the actual normalized system has an invertible zero-scale derivative
and agrees with the optimizer on its positive side, the finite-dimensional
IFT gives the precise local inverse-time branch used by the L1 endpoint. -/
theorem lowRankBell_inverse_time_branch_of_regular_zero
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {z0 y0 : Coord}
    {x0 : LowRankBellUnknown} {R : (ℝ × Coord) × LowRankBellUnknown → Y}
    (hR : ContDiffAt ℝ 1 R ((0,y0),x0)) (hR0 : R ((0,y0),x0) = 0)
    (hD : (fderiv ℝ R ((0,y0),x0) ∘L ContinuousLinearMap.inr ℝ (ℝ × Coord) LowRankBellUnknown).IsInvertible)
    (hmatch : ∀ᶠ p in 𝓝 ((0,y0),x0), 0 < p.1.1 → R p = 0 →
      inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) p.1.2 (p.1.1⁻¹) =
        lowRankBellChart z0 p.1.1 p.2) :
    ∃ Q : ℝ × Coord → Coord, ContDiffAt ℝ 1 Q (0,y0) ∧
      ∀ᶠ p : ℝ × Coord in 𝓝 (0,y0), 0 < p.1 →
        inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) p.2 (p.1⁻¹) = Q p := by
  let ψ := hR.implicitFunction (by norm_num) hD
  have hψ : ContDiffAt ℝ 1 ψ (0,y0) := hR.contDiffAt_implicitFunction (by norm_num) hD
  have hψ0 : ψ (0,y0) = x0 := hR.implicitFunction_apply_self (by norm_num) hD
  let P := fun p : ℝ × Coord => (p,ψ p)
  have hP : ContDiffAt ℝ 1 P (0,y0) := contDiffAt_id.prodMk hψ
  let Q := (fun p : (ℝ × Coord) × LowRankBellUnknown => lowRankBellChart z0 p.1.1 p.2) ∘ P
  refine ⟨Q, (lowRankBell_chart_joint_contDiff z0).contDiffAt.comp (0,y0) hP, ?_⟩
  have hP0 : P (0,y0) = ((0,y0),x0) := by simp [P,hψ0]
  have hPt : Tendsto P (𝓝 (0,y0)) (𝓝 ((0,y0),x0)) := hP0 ▸ hP.continuousAt.tendsto
  have hRnear := hR.eventually_apply_implicitFunction (pn := (by norm_num : (1 : WithTop ℕ∞) ≠ 0)) hD
  filter_upwards [hPt hmatch,hRnear] with p hp hpR hs
  exact hp hs (hpR.trans hR0)

#print axioms lowRankBell_inverse_time_branch_of_regular_zero
end Vienna08
