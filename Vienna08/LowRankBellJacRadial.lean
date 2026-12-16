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

theorem lowRankBell_scalarJacobian_invertible {a : ℝ} (ha : 0 < a) :
    ((a⁻¹)^2 • (ContinuousLinearMap.id ℝ ℝ)).IsInvertible := by
  let c := (a⁻¹)^2
  have hc : c ≠ 0 := pow_ne_zero _ (inv_ne_zero ha.ne')
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext
    intro x
    change c*(c⁻¹*x)=x
    rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  · apply ContinuousLinearMap.ext
    intro x
    change c⁻¹*(c*x)=x
    rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem lowRankBell_actual_radial_row {u : ℝ} {v : lowRankBellTransverse}
    {Q : LowRankBellUnknown → LowRankBellSystemOutput} {D : LowRankBellUnknown →L[ℝ] LowRankBellSystemOutput}
    (hu : 0 < u) (hQ : HasFDerivAt Q D (u,0,v))
    (hRow1 : (fun x => (Q x).1) =ᶠ[𝓝 (u,0,v)] fun x => 2-x.1⁻¹) :
    ∀ (a : ℝ) (b : lowRankBellTangential) (c : lowRankBellTransverse),
      (D (a,b,c)).1 = (u⁻¹)^2*a := by
  let x0 : LowRankBellUnknown := (u,0,v)
  let F := ContinuousLinearMap.fst ℝ ℝ
    ((lowRankBellTangential →L[ℝ] ℝ) × (lowRankBellTransverse →L[ℝ] ℝ))
  have hd₁ : HasFDerivAt (fun x => (Q x).1) (F ∘L D) x0 := F.hasFDerivAt.comp x0 hQ
  let P := ContinuousLinearMap.fst ℝ ℝ (lowRankBellTangential × lowRankBellTransverse)
  have hf : HasFDerivAt (P : LowRankBellUnknown → ℝ) P x0 :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := LowRankBellUnknown) (F := ℝ) P
  have hInv : HasDerivAt (fun t : ℝ => 2-t⁻¹) ((u⁻¹)^2) (P x0) := by
    change HasDerivAt (fun t : ℝ => 2-t⁻¹) ((u⁻¹)^2) u
    have h := (hasDerivAt_inv (x := u) hu.ne').const_sub (2:ℝ)
    simpa only [inv_pow,neg_neg] using h
  have hInvF := HasFDerivAt.comp (𝕜 := ℝ) (E := LowRankBellUnknown) (F := ℝ) (G := ℝ)
    x0 hInv.hasFDerivAt hf
  have he := ((hd₁.congr_of_eventuallyEq hRow1.symm).fderiv).symm.trans hInvF.fderiv
  intro a b c
  have hh := congrArg (fun m : LowRankBellUnknown →L[ℝ] ℝ => m (a,b,c)) he
  change (D (a,b,c)).1 = (ContinuousLinearMap.toSpanSingleton ℝ ((u⁻¹)^2)) a at hh
  rw [hh,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]

#print axioms lowRankBell_actual_radial_row
end Vienna08
