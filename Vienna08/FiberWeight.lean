module

public import Vienna08.FixedIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace Vienna08

theorem dot_self_pos {a : Coord} (ha : a ≠ 0) : 0 < dot a a := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have h := Finset.single_le_sum (f := fun i => a i * a i)
    (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (a i)) (Finset.mem_univ i)
  exact lt_of_lt_of_le (mul_self_pos.mpr hi) h

theorem dot_fiber_expansion (a b : Coord) (t : ℝ) :
    dot (fun i => b i - t * a i) (fun i => b i - t * a i) =
      dot a a * t ^ 2 - 2 * dot a b * t + dot b b := by
  unfold dot
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fiber_square (a b : Coord) (t : ℝ) :
    dot a a *
      (dot (fun i => b i - t * a i) (fun i => b i - t * a i) - 1) =
      (dot a a * t - dot a b) ^ 2 - discriminant a b := by
  rw [dot_fiber_expansion]
  unfold discriminant
  ring

theorem fiber_empty_of_discriminant_neg {a b : Coord} (ha : a ≠ 0)
    (hd : discriminant a b < 0) (t : ℝ) :
    ¬ dot (fun i => b i - t * a i) (fun i => b i - t * a i) ≤ 1 := by
  intro h
  have hprod := mul_nonpos_of_nonneg_of_nonpos (dot_self_pos ha).le (sub_nonpos.mpr h)
  rw [fiber_square] at hprod
  nlinarith [sq_nonneg (dot a a * t - dot a b)]

theorem fiber_mem_clipped_interval {a b : Coord} (ha : a ≠ 0)
    (hd : 0 ≤ discriminant a b) {t : ℝ} (ht : 0 < t) :
    dot (fun i => b i - t * a i) (fun i => b i - t * a i) ≤ 1 ↔
      t ∈ Set.Icc (integrationEndpoint a b false) (integrationEndpoint a b true) := by
  have hA := dot_self_pos ha
  let d := Real.sqrt (discriminant a b)
  have hdn : 0 ≤ d := Real.sqrt_nonneg _
  have hds : d ^ 2 = discriminant a b := Real.sq_sqrt hd
  have hclip (x : ℝ) : t ≤ max 0 x ↔ t ≤ x := by
    rw [le_max_iff]
    simp [not_le_of_gt ht]
  have hbounds : (dot a a * t - dot a b)^2 ≤ d^2 ↔
      -d ≤ dot a a * t - dot a b ∧ dot a a * t - dot a b ≤ d := by
    constructor
    · intro h
      constructor <;> by_contra! hbad <;> nlinarith
    · rintro ⟨h₁,h₂⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂)
        (show 0 ≤ d + (dot a a * t - dot a b) by linarith)]
  calc
    _ ↔ dot a a * (dot (fun i => b i - t * a i) (fun i => b i - t * a i) - 1) ≤ 0 := by
      constructor
      · intro h
        exact mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr h)
      · intro h
        by_contra! hbad
        exact (not_lt_of_ge h) (mul_pos hA (sub_pos.mpr hbad))
    _ ↔ (dot a a * t - dot a b)^2 ≤ d^2 := by
      rw [fiber_square, sub_nonpos, hds]
    _ ↔ _ := by
      rw [hbounds]
      simp only [Set.mem_Icc, integrationEndpoint, Bool.false_eq_true, ite_false,
        ite_true, one_mul, neg_one_mul, max_le_iff, hclip,
        div_le_iff₀ hA, le_div_iff₀ hA]
      constructor
      · rintro ⟨hl,hu⟩
        exact ⟨⟨ht.le, by linarith⟩, by linarith⟩
      · rintro ⟨⟨_,hl⟩,hu⟩
        exact ⟨by linarith, by linarith⟩

theorem fiber_singleton_of_discriminant_zero {a b : Coord} (ha : a ≠ 0)
    (hd : discriminant a b = 0) {t : ℝ}
    (ht : dot (fun i => b i - t * a i) (fun i => b i - t * a i) ≤ 1) :
    t = dot a b / dot a a := by
  have hp := mul_nonpos_of_nonneg_of_nonpos (dot_self_pos ha).le (sub_nonpos.mpr ht)
  rw [fiber_square, hd, sub_zero] at hp
  have hs : dot a a * t - dot a b = 0 := by
    by_contra h
    exact (not_lt_of_ge hp) (sq_pos_of_ne_zero h)
  exact (eq_div_iff (dot_self_pos ha).ne').mpr (by linarith)

theorem integrate_fiber_polynomial {a b : Coord} (ha : a ≠ 0)
    (hd : 0 < discriminant a b) (c : Fin 15 → Coord) (i : Fin 15) :
    (∫ t in integrationEndpoint a b false..integrationEndpoint a b true,
      ∑ j : Fin 15, t ^ j.val * c j i) = weight a b c i := by
  rw [weight, ite_eq_right (not_or_intro ha (not_le_of_gt hd))]
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => ((continuous_id.pow j.val).mul continuous_const).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_mul_const, integral_pow]
  push_cast
  rfl

end Vienna08
