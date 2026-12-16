module
public import Vienna08.LowRankBellJacInputs
public import Vienna08.LowRankBellJacRadial
public import Vienna08.LowRankBellJacTangential
public import Vienna08.LowRankBellJacTransverse
public import Vienna08.LowRankBellFaceHessian
public import Vienna08.LowRankBellJacBlockJoin
public import Vienna08.LowRankBellFeasibleNeighborhood

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 4200
set_option maxHeartbeats 750000

set_option maxHeartbeats 1150000 in
theorem lowRankBell_actualJacobian_invertible {z y : Coord} {u : ℝ} {v : lowRankBellTransverse}
    (hz : z ∈ lowRankBellLimitFaceInterior) (hu : 0 < u) :
    (fderiv ℝ (lowRankBellSystemR z) ((0,y),u,0,v) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × Coord) LowRankBellUnknown).IsInvertible := by
  let x0 : LowRankBellUnknown := (u,0,v)
  let p0 : (ℝ × Coord) × LowRankBellUnknown := ((0,y),x0)
  let R := lowRankBellSystemR z
  let Q := fun x : LowRankBellUnknown => R ((0,y),x)
  let L := ContinuousLinearMap.inr ℝ (ℝ × Coord) LowRankBellUnknown
  let D := fderiv ℝ R p0 ∘L L
  let A := (u⁻¹)^2 • ContinuousLinearMap.id ℝ ℝ
  let C := lowRankBellTransverseBlock z u
  let B := lowRankBellActualTangentBlock y z
  have hz0 : z+lowRankBellTanDir (0 : lowRankBellTangential) ∈ lowRankBellLimitFaceInterior := by
    rw [show lowRankBellTanDir (0 : lowRankBellTangential) = 0 from rfl,add_zero]
    exact hz
  have hQ : HasFDerivAt Q D x0 :=
    lowRankBell_stationary_partial_derivative (y := y) (v := v) hz0 hu
  let J : LowRankBellUnknown →L[ℝ] lowRankBellTangential :=
    (ContinuousLinearMap.fst ℝ lowRankBellTangential lowRankBellTransverse).comp
      (ContinuousLinearMap.snd ℝ ℝ (lowRankBellTangential × lowRankBellTransverse))
  have ht : Tendsto (fun x : LowRankBellUnknown => x.2.1) (𝓝 x0) (𝓝 (0 : lowRankBellTangential)) :=
    (ContinuousLinearMap.continuous (R₁ := ℝ) (R₂ := ℝ) (M₁ := LowRankBellUnknown)
      (M₂ := lowRankBellTangential) J).continuousAt.tendsto
  have hzN : ∀ᶠ x : LowRankBellUnknown in 𝓝 x0, z+lowRankBellTanDir x.2.1 ∈ lowRankBellLimitFaceInterior :=
    ht (lowRankBell_tangent_neighborhood_from hz0)
  let G : LowRankBellUnknown →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (lowRankBellTangential × lowRankBellTransverse)
  have huN : ∀ᶠ x : LowRankBellUnknown in 𝓝 x0, 0 < x.1 := by
    have ht' : Tendsto (fun x : LowRankBellUnknown => x.1) (𝓝 x0) (𝓝 u) :=
      (ContinuousLinearMap.continuous (R₁ := ℝ) (R₂ := ℝ) (M₁ := LowRankBellUnknown)
        (M₂ := ℝ) G).continuousAt.tendsto
    exact Filter.Tendsto.eventually_lt (f := fun _ => (0:ℝ)) tendsto_const_nhds ht' hu
  have hRow : ∀ᶠ x : LowRankBellUnknown in 𝓝 x0,
      (Q x).1 = 2-x.1⁻¹ ∧ (∀ k' : lowRankBellTangential, (Q x).2.1 k' =
        fderiv ℝ (lowRankBellReducedBase y) (z+lowRankBellTanDir x.2.1) (lowRankBellTanDir k')) := by
    filter_upwards [hzN,huN] with x hx hx'
    exact lowRankBell_radial_tangent_limiting_rows (y := y) (v := x.2.2) hx hx'
  have hRow1 : (fun x => (Q x).1) =ᶠ[𝓝 x0] fun x => 2-x.1⁻¹ :=
    hRow.mono fun _ h => h.1
  have hFirst : ∀ a b c, (D (a,b,c)).1 = A a :=
    lowRankBell_actual_radial_row hu hQ hRow1
  have hSecond : ∀ b c, (D (0,b,c)).2.1 = B b :=
    lowRankBell_actual_tangent_row hz hQ (hRow.mono (fun _ h => h.2))
  have hThird : ∀ w, (D (0,0,w)).2.2 = C w :=
    lowRankBell_actual_transverse_row hu hz0 hQ (fun _ => rfl)
  change D.IsInvertible
  exact lowRankBell_jacobian_block_join (z := z) (y := y) (u := u) hz hu D hFirst hSecond hThird

#print axioms lowRankBell_actualJacobian_invertible
end Vienna08
