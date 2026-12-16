module

public import Vienna08.PauliChart
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace Vienna08

theorem expectation_coordinate (A : Operator) (i : Basis) :
    expectation A (fun j => if j = i then (1 : ℂ) else 0) = (A i i).re := by
  classical
  unfold expectation
  simp [apply_ite, ite_mul, mul_ite, Finset.sum_ite_eq', eq_comm]

theorem density_diagonal_nonneg {A : Operator} (h : isDensity A) (i : Basis) :
    0 ≤ (A i i).re := by
  rw [← expectation_coordinate A i]
  exact h.1.2 _

theorem density_diagonal_sum {A : Operator} (h : isDensity A) :
    ∑ i, (A i i).re = 1 := by
  change ∑ i, Complex.reAddGroupHom (A i i) = 1
  rw [← map_sum, h.2]
  rfl

theorem density_diagonal_le_one {A : Operator} (h : isDensity A) (i : Basis) :
    (A i i).re ≤ 1 := by
  rw [← density_diagonal_sum h]
  exact Finset.single_le_sum (fun j _ => density_diagonal_nonneg h j) (Finset.mem_univ i)

theorem expectation_pair (A : Operator) (i j : Basis) (u : ℂ) :
    expectation A (fun l => (if l = i then (1 : ℂ) else 0) + (if l = j then u else 0)) =
    (A i i + A i j * u + star u * A j i + star u * A j j * u).re := by
  classical
  unfold expectation
  simp only [star_add, add_mul, mul_add]
  simp_rw [Finset.sum_add_distrib]
  simp [apply_ite, ite_mul, mul_ite, Finset.sum_ite_eq', eq_comm, mul_assoc]
  ring


theorem density_diagonal_pair_le_one {A : Operator} (h : isDensity A)
    {i j : Basis} (hij : i ≠ j) : (A i i).re + (A j j).re ≤ 1 := by
  rw [← density_diagonal_sum h]
  have hs : (∑ k ∈ ({i, j} : Finset Basis), (A k k).re) = (A i i).re + (A j j).re :=
    Finset.sum_pair hij
  rw [← hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun k _ _ => density_diagonal_nonneg h k)

theorem density_components_offdiag {A : Operator} (h : isDensity A)
    {i j : Basis} (hij : i ≠ j) :
    |(A i j).re| ≤ 1 / 2 ∧ |(A i j).im| ≤ 1 / 2 := by
  have hpair (u : ℂ) := h.1.2
    (fun l => (if l = i then (1 : ℂ) else 0) + (if l = j then u else 0))
  simp_rw [expectation_pair A i j, h.1.1 i j] at hpair
  have hsum := density_diagonal_pair_le_one h hij
  have hp := hpair 1
  have hn := hpair (-1)
  have hi := hpair Complex.I
  have hni := hpair (-Complex.I)
  norm_num [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.mul_im] at hp hn hi hni
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem density_entry_norm_le_one {A : Operator} (h : isDensity A) (i j : Basis) :
    ‖A i j‖ ≤ 1 := by
  by_cases he : i = j
  · subst j
    have hconj : (starRingEnd ℂ) (A i i) = A i i := (h.1.1 i i).symm
    have hi : (A i i).im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hnorm := Complex.norm_le_abs_re_add_abs_im (A i i)
    rw [hi, abs_zero, add_zero, abs_of_nonneg (density_diagonal_nonneg h i)] at hnorm
    exact hnorm.trans (density_diagonal_le_one h i)
  · have ⟨hr, hi⟩ := density_components_offdiag h he
    have hb := Complex.norm_le_abs_re_add_abs_im (A i j)
    linarith

theorem pauliQubit_entry_norm_le_one (p : Fin 4) (i j : Qubit) :
    ‖pauliQubit p i j‖ ≤ 1 := by
  unfold pauliQubit
  split_ifs <;> simp

theorem pauliBasis_entry_norm_le_half (k : Fin 15) (i j : Basis) :
    ‖pauliBasis k i j‖ ≤ 1 / 2 := by
  simp only [pauliBasis, norm_mul, Complex.norm_real, Real.norm_eq_abs, pauliProduct]
  norm_num
  have hi := pauliQubit_entry_norm_le_one (pauliFirst k) i.1 j.1
  have hj := pauliQubit_entry_norm_le_one (pauliSecond k) i.2 j.2
  have hp := mul_le_mul hi hj (norm_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at hp
  exact hp

theorem strictDomain_coordinate_bound {q : Coord} (hq : q ∈ strictDomain pauliBasis)
    (k : Fin 15) : |q k| ≤ 8 := by
  have hA : isDensity (affineState pauliBasis q) :=
    ⟨positiveDefinite_positiveSemidefinite hq.1, affinePauli_trace q⟩
  let A := affineState pauliBasis q
  have hterm (i j : Basis) : ‖A i j * pauliBasis k j i‖ ≤ 1 / 2 := by
    rw [norm_mul]
    have hh := mul_le_mul (density_entry_norm_le_one hA i j)
      (pauliBasis_entry_norm_le_half k j i) (norm_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)
    simpa using hh
  calc
    |q k| = ‖coordinateReadout A k‖ := by
      rw [coordinateReadout_affine]
      simp [Real.norm_eq_abs]
    _ ≤ ∑ i : Basis, ∑ j : Basis, ‖A i j * pauliBasis k j i‖ := by
      unfold coordinateReadout
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Basis, ∑ _j : Basis, (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = 8 := by norm_num [Basis, Qubit]

theorem strictDomain_bounded : Bornology.IsBounded (strictDomain pauliBasis) := by
  apply (Metric.isBounded_closedBall (x := (0 : Coord)) (r := (8 : ℝ))).subset
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
  intro k
  simpa only [Real.norm_eq_abs] using strictDomain_coordinate_bound hq k

end Vienna08
