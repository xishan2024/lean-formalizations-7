module

public import Vienna08.FiberWeight

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace Vienna08

def scalarFiber (a b : Coord) : Set ℝ :=
  {t | 0 ≤ t ∧ dot (fun i => b i - t * a i) (fun i => b i - t * a i) ≤ 1}

theorem almostEverywhere_ne (x : ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by
  rw [ae_iff]
  simp

theorem integrationEndpoint_mono {a b : Coord} (ha : a ≠ 0) :
    integrationEndpoint a b false ≤ integrationEndpoint a b true := by
  unfold integrationEndpoint
  simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
  apply max_le_max_left
  apply div_le_div_of_nonneg_right _ (dot_self_pos ha).le
  linarith [Real.sqrt_nonneg (discriminant a b)]

theorem scalarFiber_ae_interval {a b : Coord} (ha : a ≠ 0)
    (hd : 0 ≤ discriminant a b) :
    scalarFiber a b =ᵐ[(volume : Measure ℝ)]
      Set.Icc (integrationEndpoint a b false) (integrationEndpoint a b true) := by
  filter_upwards [almostEverywhere_ne 0] with t ht
  change (0 ≤ t ∧ dot (fun i => b i - t * a i) (fun i => b i - t * a i) ≤ 1) =
      (t ∈ Set.Icc (integrationEndpoint a b false) (integrationEndpoint a b true))
  apply propext
  constructor
  · rintro ⟨htn,hf⟩
    exact (fiber_mem_clipped_interval ha hd (lt_of_le_of_ne htn (Ne.symm ht))).mp hf
  · intro h
    have hnon : 0 ≤ t := le_trans (le_max_left _ _) h.1
    exact ⟨hnon,(fiber_mem_clipped_interval ha hd (lt_of_le_of_ne hnon (Ne.symm ht))).mpr h⟩

theorem scalarFiber_ae_empty_of_discriminant_nonpos {a b : Coord} (ha : a ≠ 0)
    (hd : discriminant a b ≤ 0) :
    scalarFiber a b =ᵐ[(volume : Measure ℝ)] (∅ : Set ℝ) := by
  rcases lt_or_eq_of_le hd with hneg | hzero
  · refine Filter.Eventually.of_forall fun t => ?_
    apply propext
    constructor
    · intro h
      exact (fiber_empty_of_discriminant_neg ha hneg t h.2).elim
    · exact False.elim
  · filter_upwards [almostEverywhere_ne (dot a b / dot a a)] with t ht
    apply propext
    constructor
    · intro h
      exact (ht (fiber_singleton_of_discriminant_zero ha hzero h.2)).elim
    · exact False.elim

theorem integral_scalarFiber_eq_weight {a b : Coord} (ha : a ≠ 0)
    (c : Fin 15 → Coord) (i : Fin 15) :
    (∫ t in scalarFiber a b, ∑ j : Fin 15, t ^ j.val * c j i) = weight a b c i := by
  rcases le_or_gt (discriminant a b) 0 with h | h
  · rw [setIntegral_congr_set (scalarFiber_ae_empty_of_discriminant_nonpos ha h)]
    simp [weight, h]
  · rw [setIntegral_congr_set (scalarFiber_ae_interval ha h.le),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (integrationEndpoint_mono ha),
      integrate_fiber_polynomial ha h]

theorem integral_scalarFiber_eq_weight_of_zero_coefficients
    {a b : Coord} {c : Fin 15 → Coord} (hc : c = 0) (i : Fin 15) :
    (∫ t in scalarFiber a b, ∑ j : Fin 15, t ^ j.val * c j i) = weight a b c i := by
  subst c
  unfold weight
  split <;> simp

theorem integral_scalarFiber_eq_weight_all {a b : Coord}
    (c : Fin 15 → Coord) (hzero : a = 0 → c = 0) (i : Fin 15) :
    (∫ t in scalarFiber a b, ∑ j : Fin 15, t ^ j.val * c j i) = weight a b c i := by
  by_cases h : a = 0
  · exact integral_scalarFiber_eq_weight_of_zero_coefficients (hzero h) i
  · exact integral_scalarFiber_eq_weight h c i

end Vienna08
