module
public import Vienna08.LowRankBellJacRadial
public import Vienna08.LowRankBellJacTangential
public import Vienna08.LowRankBellJacTransverse
public import Vienna08.LowRankBellFaceHessian
public import Vienna08.LowRankBellThreeBlockJacobian

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 4200
set_option maxHeartbeats 900000

theorem lowRankBell_jacobian_block_join {z y : Coord} {u : ℝ}
    (hz : z ∈ lowRankBellLimitFaceInterior) (hu : 0 < u)
    (D : LowRankBellUnknown →L[ℝ] LowRankBellSystemOutput)
    (hFirst : ∀ a b c, (D (a,b,c)).1 = ((u⁻¹)^2 • ContinuousLinearMap.id ℝ ℝ) a)
    (hSecond : ∀ b c, (D (0,b,c)).2.1 = lowRankBellActualTangentBlock y z b)
    (hThird : ∀ w, (D (0,0,w)).2.2 = lowRankBellTransverseBlock z u w) : D.IsInvertible := by
  let A := (u⁻¹)^2 • ContinuousLinearMap.id ℝ ℝ
  let B := lowRankBellActualTangentBlock y z
  let C := lowRankBellTransverseBlock z u
  have hA : A.IsInvertible := lowRankBell_scalarJacobian_invertible hu
  have hB : B.IsInvertible := lowRank_positive_dualCLM_invertible (X := lowRankBellTangential) B (fun b hb =>
    lowRankBell_reducedBase_hessian_tangent_pos (y := y) hz b hb)
  have hC : C.IsInvertible := lowRankBell_transverseBlock_invertible hz hu
  have hKer : ∀ x : LowRankBellUnknown, D x = 0 → x = 0 := by
    rintro ⟨r,k,w⟩ h0
    have ha0 : A r = 0 := (hFirst r k w).symm.trans (congrArg Prod.fst h0)
    have hr : r = 0 := by
      have h := hA.inverse_apply_self r
      rw [ha0,map_zero] at h
      exact h.symm
    subst r
    have hb0 : B k = 0 := (hSecond k w).symm.trans (congrArg (fun p : LowRankBellSystemOutput => p.2.1) h0)
    have hk : k = 0 := by
      have h := hB.inverse_apply_self k
      rw [hb0,map_zero] at h
      exact h.symm
    subst k
    have hc0 : C w = 0 := (hThird w).symm.trans (congrArg (fun p : LowRankBellSystemOutput => p.2.2) h0)
    have hw : w = 0 := by
      have h := hC.inverse_apply_self w
      rw [hc0,map_zero] at h
      exact h.symm
    subst w
    rfl
  have hInj : Function.Injective D := by
    intro x y hxy
    have hm : D (x-y) = D x-D y := D.toLinearMap.map_sub x y
    have h0 : D (x-y) = 0 := hm.trans (sub_eq_zero.mpr hxy)
    exact sub_eq_zero.mp (hKer (x-y) h0)
  let a := Classical.choose hA
  let b := Classical.choose hB
  let c := Classical.choose hC
  let e : LowRankBellUnknown ≃L[ℝ] LowRankBellSystemOutput := a.prodCongr (b.prodCongr c)
  let F : LowRankBellUnknown →ₗ[ℝ] LowRankBellUnknown := e.symm.toLinearEquiv.toLinearMap.comp D.toLinearMap
  have hF : Function.Injective F := e.symm.injective.comp hInj
  have hFs : Function.Surjective F := LinearMap.surjective_of_injective (K := ℝ) (V := LowRankBellUnknown) (f := F) hF
  have hSurj : Function.Surjective D := by
    intro x
    obtain ⟨w,hw⟩ := hFs (e.symm x)
    exact ⟨w,e.symm.injective hw⟩
  let J : LowRankBellUnknown ≃ₗ[ℝ] LowRankBellSystemOutput :=
    LinearEquiv.ofBijective D.toLinearMap ⟨hInj,hSurj⟩
  let K : LowRankBellUnknown ≃L[ℝ] LowRankBellSystemOutput :=
    LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := LowRankBellUnknown) (F := LowRankBellSystemOutput) J
  refine ⟨K, ?_⟩
  apply ContinuousLinearMap.ext
  intro p
  rfl

#print axioms lowRankBell_jacobian_block_join
end Vienna08
