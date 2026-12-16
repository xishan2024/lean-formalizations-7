module

public import Vienna08.PauliChart

@[expose] public section

open scoped BigOperators

namespace Vienna08

theorem pauliQubit_completeness (i j k l : Qubit) :
    (∑ p : Fin 4, pauliQubit p i j * pauliQubit p k l) =
      if i = l ∧ j = k then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_succ, pauliQubit, Complex.I_sq,
      show (2 : Fin 4) ≠ 1 by decide,
      show (Fin.succ (2 : Fin 3) : Fin 4) ≠ 1 by decide]

theorem pauliProduct_completeness (i j k l : Basis) :
    (∑ p : Fin 4, ∑ r : Fin 4, pauliProduct p r i j * pauliProduct p r k l) =
      if i = l ∧ j = k then 4 else 0 := by
  let a := fun p : Fin 4 => pauliQubit p i.1 j.1 * pauliQubit p k.1 l.1
  let b := fun r : Fin 4 => pauliQubit r i.2 j.2 * pauliQubit r k.2 l.2
  calc
    (∑ p : Fin 4, ∑ r : Fin 4, pauliProduct p r i j * pauliProduct p r k l) =
        ∑ p : Fin 4, ∑ r : Fin 4, a p * b r := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
      dsimp [a, b, pauliProduct]
      ring
    _ = (∑ p, a p) * (∑ r, b r) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      dsimp [a,b]
      rw [pauliQubit_completeness, pauliQubit_completeness]
      have h : (i = l ∧ j = k) ↔ (i.1 = l.1 ∧ j.1 = k.1) ∧ (i.2 = l.2 ∧ j.2 = k.2) := by
        constructor
        · rintro ⟨rfl,rfl⟩
          simp
        · rintro ⟨⟨h₁,h₂⟩, ⟨h₃,h₄⟩⟩
          exact ⟨Prod.ext h₁ h₃, Prod.ext h₂ h₄⟩
      simp only [h]
      split_ifs <;> norm_num at * <;> tauto


abbrev PauliIndex := Fin 4 × Fin 4

noncomputable def fullPauliCoefficient (A : Operator) (p : PauliIndex) : ℂ :=
  ∑ ij : Basis × Basis, A ij.1 ij.2 * pauliProduct p.1 p.2 ij.2 ij.1

theorem fullPauli_expansion (A : Operator) (i j : Basis) :
    (∑ p : PauliIndex, fullPauliCoefficient A p * pauliProduct p.1 p.2 i j) =
    4 * A i j := by
  unfold fullPauliCoefficient
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  let f : Basis × Basis → ℂ := fun ij => A ij.1 ij.2
  have h (ij : Basis × Basis) :
      (∑ p : PauliIndex, f ij * pauliProduct p.1 p.2 ij.2 ij.1 *
        pauliProduct p.1 p.2 i j) =
      if ij = (i,j) then 4 * f ij else 0 := by
    simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_prod_type, pauliProduct_completeness]
    by_cases h' : ij = (i,j)
    · subst ij
      simp
      ring
    · have hp : ¬(ij.2 = j ∧ ij.1 = i) := fun h'' => h' (Prod.ext h''.2 h''.1)
      simp [hp, h']
  change (∑ ij : Basis × Basis, ∑ p : PauliIndex,
    f ij * pauliProduct p.1 p.2 ij.2 ij.1 * pauliProduct p.1 p.2 i j) = _
  simp_rw [h]
  simp [Finset.sum_ite_eq', f]

theorem fullPauliCoefficient_real {A : Operator} (hA : hermitian A) (p : PauliIndex) :
    ((fullPauliCoefficient A p).re : ℂ) = fullPauliCoefficient A p := by
  apply Complex.conj_eq_iff_re.1
  unfold fullPauliCoefficient
  rw [map_sum]
  calc
    (∑ ij : Basis × Basis, (starRingEnd ℂ) (A ij.1 ij.2 * pauliProduct p.1 p.2 ij.2 ij.1)) =
        ∑ ij : Basis × Basis, A ij.2 ij.1 * pauliProduct p.1 p.2 ij.1 ij.2 := by
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [map_mul, starRingEnd_apply, starRingEnd_apply, ← hA ij.1 ij.2,
        ← pauliProduct_hermitian p.1 p.2 ij.2 ij.1]
    _ = _ := Equiv.sum_comp (Equiv.prodComm Basis Basis) (fun ij =>
      A ij.1 ij.2 * pauliProduct p.1 p.2 ij.2 ij.1)

theorem coordinateReadout_half (A : Operator) (k : Fin 15) :
    coordinateReadout A k =
      (((1 / 2 : ℝ) : ℂ)) * fullPauliCoefficient A (pauliFirst k, pauliSecond k) := by
  unfold coordinateReadout fullPauliCoefficient
  simp only [Fintype.sum_prod_type, pauliBasis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem coordinateReadout_real {A : Operator} (hA : hermitian A) (k : Fin 15) :
    ((coordinateReadout A k).re : ℂ) = coordinateReadout A k := by
  rw [coordinateReadout_half, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.ofReal_mul, fullPauliCoefficient_real hA]

noncomputable def pauliCoordinates (A : Operator) : Coord :=
  fun k => (coordinateReadout A k).re

private def orderedPauli (p : Fin 16) : PauliIndex :=
  (finProdFinEquiv (m := 4) (n := 4)).symm p

private theorem orderedPauli_succ (k : Fin 15) :
    orderedPauli k.succ = (pauliFirst k, pauliSecond k) := rfl

private theorem orderedPauli_zero : orderedPauli 0 = (0,0) := rfl

theorem fullPauli_zeroCoefficient (A : Operator) :
    fullPauliCoefficient A (0,0) = ∑ i, A i i := by
  unfold fullPauliCoefficient
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have hh (j : Basis) : pauliProduct 0 0 j i = if j = i then 1 else 0 := by
    simp only [pauliProduct, pauliQubit, if_pos rfl]
    by_cases he : j = i
    · subst j
      simp
    · have hx : ¬ (j.1 = i.1 ∧ j.2 = i.2) := fun hh => he (Prod.ext hh.1 hh.2)
      simp [he]
      by_cases h₁ : j.1 = i.1
      · have h₂ : j.2 ≠ i.2 := fun h₂ => hx ⟨h₁,h₂⟩
        simp [h₁,h₂]
      · simp [h₁]
  simp [hh, mul_ite, Finset.sum_ite_eq']

theorem affinePauli_reconstruct {A : Operator} (hA : hermitian A)
    (ht : (∑ i, A i i) = 1) :
    affineState pauliBasis (pauliCoordinates A) = A := by
  ext i j
  let f : PauliIndex → ℂ := fun p => fullPauliCoefficient A p * pauliProduct p.1 p.2 i j
  have hf : (∑ p : Fin 16, f (orderedPauli p)) = 4 * A i j := by
    rw [show (∑ p : Fin 16, f (orderedPauli p)) = ∑ p : PauliIndex, f p from
      Equiv.sum_comp (finProdFinEquiv (m:=4) (n:=4)).symm f]
    exact fullPauli_expansion A i j
  rw [Fin.sum_univ_succ, orderedPauli_zero] at hf
  simp_rw [orderedPauli_succ] at hf
  have hzero : f (0,0) = if i = j then 1 else 0 := by
    change fullPauliCoefficient A (0,0) * pauliProduct 0 0 i j = _
    rw [fullPauli_zeroCoefficient, ht, one_mul]
    simp only [pauliProduct, pauliQubit, if_pos rfl]
    by_cases h : i = j
    · subst j
      simp
    · have hn : ¬(i.1=j.1 ∧ i.2=j.2) := fun x => h (Prod.ext x.1 x.2)
      by_cases h1 : i.1=j.1
      · have h2 : i.2≠j.2 := fun h2 => hn ⟨h1,h2⟩
        simp [h,h1,h2]
      · simp [h,h1]
  have hterm (k : Fin 15) : f (pauliFirst k, pauliSecond k) =
      4 * ((pauliCoordinates A k : ℂ) * pauliBasis k i j) := by
    unfold pauliCoordinates
    rw [coordinateReadout_real hA k, coordinateReadout_half]
    unfold f pauliBasis
    norm_num
    ring
  apply mul_left_cancel₀ (a := (4 : ℂ)) (by norm_num)
  rw [← hf, hzero]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  unfold affineState
  rw [mul_add]
  congr 1
  by_cases h : i = j <;> simp [h]

end Vienna08
