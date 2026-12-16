module

public import Vienna08.SpectralLogIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open scoped ComplexOrder Matrix.Norms.Operator
open Matrix

namespace Vienna08

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_operator_line (A V : Operator) (x : ℝ) :
    HasDerivAt (fun t : ℝ => A + t • V) V x := by
  change HasDerivAt ((fun _ : ℝ => A) + fun t => t • V) V x
  simpa only [id_eq, one_smul, zero_add] using
    (hasDerivAt_const x A).add ((hasDerivAt_id x).smul_const V)

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_operatorInv_line (B V : Operator) (hB : IsUnit B) :
    HasDerivAt (fun t : ℝ => (B + t • V)⁻¹) (- (B⁻¹ * V * B⁻¹)) 0 := by
  let W := hB.unit
  have hW : (W : Operator) = B := hB.unit_spec
  have hi : ((W⁻¹ : Operatorˣ) : Operator) = B⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hW, Ring.inverse_unit]
  have hF := hasFDerivAt_ringInverse (𝕜 := ℝ) W
  rw [hW, hi] at hF
  have hp : HasFDerivAt Ring.inverse
      (- ContinuousLinearMap.mulLeftRight ℝ Operator B⁻¹ B⁻¹) (B + (0 : ℝ) • V) := by
    simpa only [zero_smul, add_zero] using hF
  simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse,
    _root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply] using
    hp.comp_hasDerivAt (0 : ℝ) (hasDerivAt_operator_line B V 0)

theorem logSegment_operator_line (A V : Operator) (t u : ℝ) :
    logSegment (A + t • V) u = logSegment A u + t • (u • V) := by
  unfold logSegment
  rw [smul_add, add_assoc, smul_comm u t V]

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_logIntegrand_line (A V : Operator) {u : ℝ}
    (h : IsUnit (logSegment A u)) :
    HasDerivAt (fun t : ℝ => logIntegrand (A + t • V) u)
      ((logSegment A u)⁻¹ * V * (logSegment A u)⁻¹) 0 := by
  let B := logSegment A u
  have h₀ := (hasDerivAt_operator_line A V 0).sub_const (1 : Operator)
  have h₁ := hasDerivAt_operatorInv_line B (u • V) h
  have hp := h₀.mul h₁
  have hreduce : logSegment A u = (1 : Operator) + u • (A - 1) := by
    dsimp [logSegment]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have he : (1 : Operator) - u • ((A - 1) * B⁻¹) = B⁻¹ := by
    have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp h)
    change logSegment A u * B⁻¹ = 1 at hmul
    rw [hreduce, add_mul, one_mul, smul_mul_assoc] at hmul
    exact (eq_sub_of_add_eq hmul).symm
  have he' : V * B⁻¹ + (A - 1) * -(B⁻¹ * (u • V) * B⁻¹) = B⁻¹ * V * B⁻¹ := by
    simp only [mul_neg, ← sub_eq_add_neg, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
    calc
      _ = ((1 : Operator) - u • ((A - 1) * B⁻¹)) * V * B⁻¹ := by
        simp only [sub_mul, one_mul, smul_mul_assoc]
      _ = _ := by rw [he]
  have ht : (fun t : ℝ => logIntegrand (A + t • V) u) =
      ((fun t : ℝ => A + t • V - 1) * fun t : ℝ => (B + t • (u • V))⁻¹) := by
    funext t
    change (A + t • V - 1) * (logSegment (A + t • V) u)⁻¹ =
      (A + t • V - 1) * (B + t • (u • V))⁻¹
    rw [logSegment_operator_line]
  rw [ht]
  change HasDerivAt _ (B⁻¹ * V * B⁻¹) _
  simpa only [zero_smul, add_zero, he'] using hp

end Vienna08
