module

public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

open HahnSeries
namespace Vienna08

variable {K : Type*} [Field K] [CharZero K]

/-- The residue of a formal Laurent differential, as a coefficient of its
function in a local parameter. -/
def localResidue (f : LaurentSeries K) : K := f.coeff (-1)

theorem laurent_derivative_coeff (f : LaurentSeries K) (n : ℤ) :
    (LaurentSeries.derivative K f).coeff n = ((n + 1 : ℤ) : K) * f.coeff (n+1) := by
  simp [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

theorem residue_exact (f : LaurentSeries K) :
    localResidue (LaurentSeries.derivative K f) = 0 := by
  rw [localResidue, laurent_derivative_coeff]
  norm_num

private theorem order_leading_bound (f : LaurentSeries K) {n : ℤ} (hf : f ≠ 0)
    (h : ∀ m < n, f.coeff m = 0) : n ≤ f.order := by
  by_contra! h'
  exact hf (coeff_order_eq_zero.mp (h f.order h'))

private theorem order_derivative_of_nonzero_order (f : LaurentSeries K) (hn : f.order ≠ 0) :
    (LaurentSeries.derivative K f).order = f.order - 1 := by
  have hf : f ≠ 0 := by rintro rfl; exact hn order_zero
  have hlead : (LaurentSeries.derivative K f).coeff (f.order-1) ≠ 0 := by
    rw [laurent_derivative_coeff, sub_add_cancel]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (fun h => hf (coeff_order_eq_zero.mp h))
  refine le_antisymm (order_le_of_coeff_ne_zero hlead)
    (order_leading_bound _ (ne_zero_of_coeff_ne_zero hlead) ?_)
  intro m hm
  rw [laurent_derivative_coeff, coeff_eq_zero_of_lt_order (by omega : m+1 < f.order), mul_zero]

private theorem order_inverse_laurent (f : LaurentSeries K) (hf : f ≠ 0) :
    f⁻¹.order = -f.order := by
  have h := HahnSeries.order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, order_one] at h
  omega

theorem residue_logarithmic_of_nonzero_order (f : LaurentSeries K) (hn : f.order ≠ 0) :
    localResidue ((LaurentSeries.derivative K f) / f) = (f.order : K) := by
  have hf : f ≠ 0 := by rintro rfl; exact hn order_zero
  have hD := order_derivative_of_nonzero_order f hn
  have hI := order_inverse_laurent f hf
  have he : (LaurentSeries.derivative K f).order + f⁻¹.order = (-1 : ℤ) := by omega
  have hlead : f.coeff f.order * f⁻¹.coeff f⁻¹.order = 1 := by
    have hzero : f.order + f⁻¹.order = 0 := by omega
    rw [← leadingCoeff_eq, ← leadingCoeff_eq, ← coeff_mul_order_add_order f f⁻¹, hzero, mul_inv_cancel₀ hf]
    simp
  rw [localResidue, div_eq_mul_inv, ← he, coeff_mul_order_add_order, leadingCoeff_eq, leadingCoeff_eq,
    hD, laurent_derivative_coeff, sub_add_cancel, mul_assoc, hlead, mul_one]

theorem order_logarithmic_of_zero_order (f : LaurentSeries K) (hf0 : f.order = 0) :
    0 ≤ (LaurentSeries.derivative K f / f).order := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hd : LaurentSeries.derivative K f = 0
  · simp [hd]
  rw [div_eq_mul_inv, HahnSeries.order_mul hd (inv_ne_zero hf),
    order_inverse_laurent f hf, hf0, neg_zero, add_zero]
  apply order_leading_bound _ hd
  intro m hm
  rcases lt_or_eq_of_le (show m + 1 ≤ 0 by omega) with h | h
  · rw [laurent_derivative_coeff, coeff_eq_zero_of_lt_order (hf0.symm ▸ h), mul_zero]
  · rw [laurent_derivative_coeff, h, Int.cast_zero, zero_mul]

theorem residue_logarithmic (f : LaurentSeries K) :
    localResidue (LaurentSeries.derivative K f / f) = (f.order : K) := by
  by_cases h : f.order = 0
  · rw [localResidue, h, Int.cast_zero]
    exact coeff_eq_zero_of_lt_order ((by decide : (-1 : ℤ) < 0).trans_le
      (order_logarithmic_of_zero_order f h))
  · exact residue_logarithmic_of_nonzero_order f h

/-- Adding a differential with zero residue does not alter the obstruction at
a zero or a pole. In particular this covers an additive term regular at the
chosen point in a primitive adjunction. -/
theorem log_relation_forces_order_zero_of_residue_zero {f g w : LaurentSeries K}
    (hw : localResidue w = 0)
    (he : LaurentSeries.derivative K g = LaurentSeries.derivative K f / f + w) :
    f.order = 0 := by
  have h := congrArg localResidue he
  rw [residue_exact] at h
  change (0 : K) = (LaurentSeries.derivative K f / f).coeff (-1) + w.coeff (-1) at h
  change w.coeff (-1) = 0 at hw
  rw [hw, add_zero] at h
  have h' := residue_logarithmic f
  exact Int.cast_eq_zero.mp (h'.symm.trans h.symm)

theorem exact_logarithmic_forces_local_order_zero {f g : LaurentSeries K}
    (he : LaurentSeries.derivative K g = LaurentSeries.derivative K f / f) :
    f.order = 0 := by
  by_contra hn
  have h := (residue_exact g).symm.trans ((congrArg localResidue he).trans
    (residue_logarithmic_of_nonzero_order f hn))
  exact hn (Int.cast_eq_zero.mp h.symm)

/-- At a local parameter, a nonconstant principal part cannot have logarithmic
derivative: an exact primitive of a logarithmic differential has no pole. -/
theorem exact_logarithmic_forces_no_local_pole {f g : LaurentSeries K}
    (he : LaurentSeries.derivative K g = LaurentSeries.derivative K f / f) :
    0 ≤ g.order := by
  have hf0 := exact_logarithmic_forces_local_order_zero he
  by_contra! hn
  have hd := order_derivative_of_nonzero_order g hn.ne
  have hD : LaurentSeries.derivative K g ≠ 0 := by
    intro h
    rw [h, order_zero] at hd
    omega
  have hf : f ≠ 0 := by intro h; apply hD; simp [he,h]
  have hdf : LaurentSeries.derivative K f ≠ 0 := by intro h; apply hD; simp [he,h]
  have hl : 0 ≤ (LaurentSeries.derivative K f).order := by
    apply order_leading_bound _ hdf
    intro m hm
    rcases lt_or_eq_of_le (show m + 1 ≤ 0 by omega) with h | h
    · rw [laurent_derivative_coeff, coeff_eq_zero_of_lt_order (hf0.symm ▸ h), mul_zero]
    · rw [laurent_derivative_coeff, h, Int.cast_zero, zero_mul]
  rw [he, div_eq_mul_inv, HahnSeries.order_mul hdf (inv_ne_zero hf),
    order_inverse_laurent f hf, hf0] at hd
  omega

theorem logarithmic_coeff_zero_below_residue (f : LaurentSeries K) {n : ℤ}
    (hn : n < -1) :
    (LaurentSeries.derivative K f / f).coeff n = 0 := by
  by_cases h : f.order = 0
  · exact coeff_eq_zero_of_lt_order (hn.trans ((by decide : (-1 : ℤ) < 0).trans_le
      (order_logarithmic_of_zero_order f h)))
  · have hf : f ≠ 0 := by rintro rfl; exact h order_zero
    have hd := order_derivative_of_nonzero_order f h
    have hdf : LaurentSeries.derivative K f ≠ 0 := by
      intro h'
      have hlead : (LaurentSeries.derivative K f).coeff (f.order-1) ≠ 0 := by
        rw [laurent_derivative_coeff, sub_add_cancel]
        exact mul_ne_zero (Int.cast_ne_zero.mpr h) (fun e => hf (coeff_order_eq_zero.mp e))
      exact hlead (by simp [h'])
    have horder : (LaurentSeries.derivative K f / f).order = -1 := by
      rw [div_eq_mul_inv, HahnSeries.order_mul hdf (inv_ne_zero hf), hd,
        order_inverse_laurent f hf]
      omega
    exact coeff_eq_zero_of_lt_order (horder.symm ▸ hn)

theorem additive_log_relation_forces_order_zero {f g t : LaurentSeries K} (c : K)
    (he : LaurentSeries.derivative K g =
      LaurentSeries.derivative K f / f + c • LaurentSeries.derivative K t) :
    f.order = 0 := by
  apply exact_logarithmic_forces_local_order_zero (g := g-c • t)
  rw [map_sub, map_smul, he, add_sub_cancel_right]

theorem multiplicative_log_relation_forces_no_pole {f g t : LaurentSeries K} (c : K)
    (he : LaurentSeries.derivative K g =
      LaurentSeries.derivative K f / f + c • (LaurentSeries.derivative K t / t)) :
    0 ≤ g.order := by
  by_contra! hn
  have hneg : g.order - 1 < -1 := by omega
  have hlead : (LaurentSeries.derivative K g).coeff (g.order-1) ≠ 0 := by
    rw [laurent_derivative_coeff, sub_add_cancel]
    have hg : g ≠ 0 := by rintro rfl; simp at hn
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn.ne) (fun h => hg (coeff_order_eq_zero.mp h))
  apply hlead
  rw [he]
  simp only [coeff_add', Pi.add_apply, coeff_smul,
    logarithmic_coeff_zero_below_residue f hneg,
    logarithmic_coeff_zero_below_residue t hneg, smul_zero, add_zero]

end Vienna08
