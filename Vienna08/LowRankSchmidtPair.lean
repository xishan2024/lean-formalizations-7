module
public import Vienna08.LowRankSchmidtFace

@[expose] public section

open Matrix Set Filter
open scoped ComplexOrder Topology

namespace Vienna08
set_option maxRecDepth 3000
set_option maxHeartbeats 750000

theorem lowRankSchmidt_twoResolvent_annihilation {a b x z u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hz : 0 ≤ z) (hxz : x ≠ z)
    (hu₀ : 0 ≤ u) (hu₁ : u < 1) (hv₀ : 0 ≤ v) (hv₁ : v < 1)
    (huv : u ≠ v) (W : Operator)
    (h₁ : W * (logSegment (lowRankSchmidtDiagonal x z) u)⁻¹ *
      lowRankSchmidtPure a b = 0)
    (h₂ : W * (logSegment (lowRankSchmidtDiagonal x z) v)⁻¹ *
      lowRankSchmidtPure a b = 0) :
    W * (1-lowRankSchmidtQ) = 0 := by
  let d := fun (s : ℝ) (i : Basis) => ((1-s+s*lowRankSchmidtSpectrum x z i : ℝ) : ℂ)
  have hd (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s < 1) (i : Basis) : d s i ≠ 0 := by
    have hi : 0 ≤ lowRankSchmidtSpectrum x z i := by
      unfold lowRankSchmidtSpectrum
      split_ifs <;> first | assumption | exact le_rfl
    exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg (sub_pos.mpr hs₁) (mul_nonneg hs₀ hi)).ne'
  have hInv (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s < 1) :
      (logSegment (lowRankSchmidtDiagonal x z) s)⁻¹ = diagonal (fun i => (d s i)⁻¹) := by
    rw [lowRankSchmidtDiagonal,logSegment_diagonal]
    change (diagonal (d s))⁻¹ = _
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd s hs₀ hs₁ i)
  let α := (Real.sqrt a : ℂ)
  let β := (Real.sqrt b : ℂ)
  have hα : α ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos ha).ne'
  have hβ : β ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hb).ne'
  have hlin (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s < 1)
      (h : W * (logSegment (lowRankSchmidtDiagonal x z) s)⁻¹ *
        lowRankSchmidtPure a b = 0) (i : Basis) :
      W i (0,0) * α * d s (1,1) + W i (1,1) * β * d s (0,0) = 0 := by
    have H := congrArg (fun M : Operator => M i (0,0)) h
    rw [Matrix.mul_assoc,hInv s hs₀ hs₁] at H
    simp only [Matrix.mul_apply,Matrix.diagonal_mul,Matrix.zero_apply] at H
    norm_num [Basis,Qubit,Fintype.sum_prod_type,Fin.sum_univ_two,lowRankSchmidtPure,
      Matrix.vecMulVec,lowRankSchmidtVec,Pi.star_apply,Complex.star_def] at H
    have H' : (W i (0,0) * ((d s (0,0))⁻¹ * (α*α)) +
        W i (1,1) * ((d s (1,1))⁻¹ * (β*α))) = 0 := H
    have hy : (W i (0,0) * α * d s (1,1) + W i (1,1) * β * d s (0,0)) * α =
        (W i (0,0) * ((d s (0,0))⁻¹ * (α*α)) +
        W i (1,1) * ((d s (1,1))⁻¹ * (β*α))) * (d s (0,0) * d s (1,1)) := by
      field_simp [hd s hs₀ hs₁ (0,0),hd s hs₀ hs₁ (1,1)] <;> ring
    rw [H',zero_mul] at hy
    exact (mul_eq_zero.mp hy).resolve_right hα
  have hdet : d u (1,1) * d v (0,0) - d v (1,1) * d u (0,0) ≠ 0 := by
    have he : d u (1,1) * d v (0,0) - d v (1,1) * d u (0,0) =
        ((u-v : ℝ) : ℂ) * ((z-x : ℝ) : ℂ) := by
      norm_num [d,lowRankSchmidtSpectrum]
      push_cast
      ring
    rw [he]
    exact mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr huv)
      (by exact_mod_cast sub_ne_zero.mpr (Ne.symm hxz))
  have hw₀ (i : Basis) : W i (0,0) = 0 := by
    have H₁ := hlin u hu₀ hu₁ h₁ i
    have H₂ := hlin v hv₀ hv₁ h₂ i
    have hh : W i (0,0) * α * (d u (1,1) * d v (0,0) - d v (1,1) * d u (0,0)) = 0 := by
      linear_combination d v (0,0) * H₁ - d u (0,0) * H₂
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hdet)).resolve_right hα
  have hw₁ (i : Basis) : W i (1,1) = 0 := by
    have H₁ := hlin u hu₀ hu₁ h₁ i
    have H₂ := hlin v hv₀ hv₁ h₂ i
    have hh : W i (1,1) * β * (d u (1,1) * d v (0,0) - d v (1,1) * d u (0,0)) = 0 := by
      linear_combination d u (1,1) * H₂ - d v (1,1) * H₁
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hdet)).resolve_right hβ
  ext i ⟨j,k⟩
  fin_cases j <;> fin_cases k <;>
    simp [lowRankSchmidtQ,Matrix.mul_sub,Matrix.mul_diagonal,hw₀,hw₁]

#print axioms lowRankSchmidt_twoResolvent_annihilation
end Vienna08
