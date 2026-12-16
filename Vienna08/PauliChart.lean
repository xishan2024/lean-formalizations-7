module

public import Vienna08.FixedIntegral
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace Vienna08

def pauliQubit (p : Fin 4) (i j : Qubit) : ℂ :=
  if p = 0 then (if i = j then 1 else 0)
  else if p = 1 then (if i = j then 0 else 1)
  else if p.val = 2 then
    (if i = j then 0 else if i = 0 then -Complex.I else Complex.I)
  else (if i = j then if i = 0 then 1 else -1 else 0)

theorem pauliQubit_hermitian (p : Fin 4) (i j : Qubit) :
    pauliQubit p j i = star (pauliQubit p i j) := by
  fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [pauliQubit, Complex.star_def]

theorem pauliQubit_trace (p : Fin 4) :
    (∑ i, pauliQubit p i i) = if p = 0 then 2 else 0 := by
  fin_cases p <;> simp [Fin.sum_univ_two, pauliQubit]

def pauliProduct (p r : Fin 4) : Operator :=
  fun i j => pauliQubit p i.1 j.1 * pauliQubit r i.2 j.2

theorem pauliProduct_hermitian (p r : Fin 4) : hermitian (pauliProduct p r) := by
  intro i j
  simp only [pauliProduct, star_mul]
  rw [pauliQubit_hermitian p i.1 j.1, pauliQubit_hermitian r i.2 j.2]
  ring

theorem pauliProduct_trace (p r : Fin 4) :
    (∑ i, pauliProduct p r i i) = if p = 0 ∧ r = 0 then 4 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [pauliProduct]
  simp_rw [← Finset.mul_sum, pauliQubit_trace]
  rw [← Finset.sum_mul, pauliQubit_trace]
  by_cases hp : p = 0 <;> by_cases hr : r = 0 <;> norm_num [hp, hr]

def pauliFirst (k : Fin 15) : Fin 4 :=
  ⟨(k.val + 1) / 4, by omega⟩

def pauliSecond (k : Fin 15) : Fin 4 :=
  ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

theorem pauliIndices_not_both_zero (k : Fin 15) :
    ¬ (pauliFirst k = 0 ∧ pauliSecond k = 0) := by
  rintro ⟨h₁, h₂⟩
  have hq := congrArg Fin.val h₁
  have hr := congrArg Fin.val h₂
  simp only [pauliFirst, pauliSecond, Fin.val_zero] at hq hr
  omega

noncomputable def pauliBasis (k : Fin 15) : Operator :=
  fun i j => ((1 / 2 : ℝ) : ℂ) * pauliProduct (pauliFirst k) (pauliSecond k) i j

theorem pauliBasis_trace (k : Fin 15) :
    (∑ i, pauliBasis k i i) = 0 := by
  simp only [pauliBasis]
  rw [← Finset.mul_sum, pauliProduct_trace, if_neg (pauliIndices_not_both_zero k)]
  simp

theorem pauliBasis_hermitian (k : Fin 15) : hermitian (pauliBasis k) := by
  intro i j
  unfold pauliBasis
  have h := pauliProduct_hermitian (pauliFirst k) (pauliSecond k) i j
  rw [h, star_mul]
  have hreal : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [hreal]
  ring

theorem pauliQubit_pairTrace (p r : Fin 4) :
    (∑ i : Qubit, ∑ j : Qubit, pauliQubit p i j * pauliQubit r j i) =
      if p = r then 2 else 0 := by
  fin_cases p <;> fin_cases r <;>
    norm_num [Fin.sum_univ_two, pauliQubit, Complex.I_sq]

theorem pauliIndices_injective :
    Function.Injective (fun k : Fin 15 => (pauliFirst k, pauliSecond k)) := by
  intro p q h
  have ha := congrArg (fun z : Fin 4 × Fin 4 => z.1.val) h
  have hb := congrArg (fun z : Fin 4 × Fin 4 => z.2.val) h
  change (p.val + 1) / 4 = (q.val + 1) / 4 at ha
  change (p.val + 1) % 4 = (q.val + 1) % 4 at hb
  apply Fin.ext
  omega

theorem pauliProduct_pairTrace (p r q s : Fin 4) :
    (∑ i : Basis, ∑ j : Basis, pauliProduct p r i j * pauliProduct q s j i) =
      (if p = q then 2 else 0) * (if r = s then 2 else 0) := by
  let a := fun i j : Qubit => pauliQubit p i j * pauliQubit q j i
  let b := fun i j : Qubit => pauliQubit r i j * pauliQubit s j i
  calc
    (∑ i : Basis, ∑ j : Basis, pauliProduct p r i j * pauliProduct q s j i) =
        ∑ i : Qubit, ∑ k : Qubit, ∑ j : Qubit, ∑ l : Qubit, a i j * b k l := by
      simp only [Fintype.sum_prod_type, pauliProduct]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      dsimp [a, b]
      ring
    _ = (∑ i : Qubit, ∑ j : Qubit, a i j) * (∑ k : Qubit, ∑ l : Qubit, b k l) := by
      simp only [← Finset.mul_sum]
      simp only [← Finset.sum_mul]
      simp only [← Finset.mul_sum]
      simp only [← Finset.sum_mul]
    _ = _ := by
      dsimp [a, b]
      rw [pauliQubit_pairTrace, pauliQubit_pairTrace]

theorem pauliBasis_pairTrace (k l : Fin 15) :
    (∑ i : Basis, ∑ j : Basis, pauliBasis k i j * pauliBasis l j i) =
      if k = l then 1 else 0 := by
  let c : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hterm (i j : Basis) :
      pauliBasis k i j * pauliBasis l j i =
        c * c * (pauliProduct (pauliFirst k) (pauliSecond k) i j *
          pauliProduct (pauliFirst l) (pauliSecond l) j i) := by
    unfold c pauliBasis
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [pauliProduct_pairTrace]
  by_cases hkl : k = l
  · subst l
    norm_num [c]
  · have hn : ¬ (pauliFirst k = pauliFirst l ∧ pauliSecond k = pauliSecond l) := by
      intro h
      exact hkl (pauliIndices_injective (Prod.ext h.1 h.2))
    by_cases h₁ : pauliFirst k = pauliFirst l
    · have h₂ : pauliSecond k ≠ pauliSecond l := fun h₂ => hn ⟨h₁, h₂⟩
      simp [hkl, h₁, h₂]
    · simp [hkl, h₁]

noncomputable def coordinateReadout (A : Operator) (k : Fin 15) : ℂ :=
  ∑ i : Basis, ∑ j : Basis, A i j * pauliBasis k j i

theorem coordinateReadout_affine (q : Coord) (k : Fin 15) :
    coordinateReadout (affineState pauliBasis q) k = (q k : ℂ) := by
  classical
  let f (i j : Basis) (l : Fin 15) : ℂ :=
    (q l : ℂ) * pauliBasis l i j * pauliBasis k j i
  let d : ℂ := 1 / 4
  have hdiag :
      (∑ i : Basis, ∑ j : Basis, (if i = j then d else 0) * pauliBasis k j i) = 0 := by
    have h (i : Basis) :
        (∑ j : Basis, (if i = j then d else 0) * pauliBasis k j i) = d * pauliBasis k i i := by
      simp [ite_mul, Finset.sum_ite_eq', eq_comm]
    simp_rw [h, ← Finset.mul_sum, pauliBasis_trace, mul_zero]
  have hsum :
      (∑ i : Basis, ∑ j : Basis, ∑ l : Fin 15, f i j l) =
        ∑ l : Fin 15, (q l : ℂ) * (if l = k then 1 else 0) := by
    calc
      (∑ i : Basis, ∑ j : Basis, ∑ l : Fin 15, f i j l) =
          ∑ i : Basis, ∑ l : Fin 15, ∑ j : Basis, f i j l := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ l : Fin 15, ∑ i : Basis, ∑ j : Basis, f i j l := Finset.sum_comm
      _ = ∑ l : Fin 15, (q l : ℂ) * (if l = k then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [← pauliBasis_pairTrace l k]
        simp only [Finset.mul_sum, f, mul_assoc]
  unfold coordinateReadout affineState
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  change (∑ i : Basis, ∑ j : Basis, (if i = j then d else 0) * pauliBasis k j i) +
    (∑ i : Basis, ∑ j : Basis, ∑ l : Fin 15, f i j l) = _
  rw [hdiag, hsum, zero_add]
  simp [mul_ite]

theorem affinePauli_injective : Function.Injective (affineState pauliBasis) := by
  intro q r h
  funext k
  have hc := congrArg (fun A => coordinateReadout A k) h
  change coordinateReadout (affineState pauliBasis q) k =
    coordinateReadout (affineState pauliBasis r) k at hc
  rw [coordinateReadout_affine, coordinateReadout_affine] at hc
  exact_mod_cast hc

theorem affinePauli_trace (q : Coord) :
    (∑ i : Basis, affineState pauliBasis q i i) = 1 := by
  have hId : (∑ _i : Basis, (1 : ℂ) / 4) = 1 := by
    norm_num [Basis, Qubit]
  simp only [affineState, if_pos rfl, ite_true, Finset.sum_add_distrib]
  rw [hId, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, pauliBasis_trace, mul_zero, Finset.sum_const_zero, add_zero]

theorem affinePauli_hermitian (q : Coord) :
    hermitian (affineState pauliBasis q) := by
  intro i j
  change affineState pauliBasis q j i = (starRingEnd ℂ) (affineState pauliBasis q i j)
  simp only [affineState, map_add, map_sum, map_mul, Complex.conj_ofReal]
  have hdiag :
      (if j = i then (1 : ℂ) / 4 else 0) =
        (starRingEnd ℂ) (if i = j then (1 : ℂ) / 4 else 0) := by
    by_cases h : i = j
    · subst j
      have hc : (starRingEnd ℂ) (4 : ℂ) = 4 := map_natCast _ 4
      simp [map_div₀, hc]
    · simp [h, Ne.symm h]
  rw [hdiag]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pauliBasis_hermitian k i j]
  rfl

private def twoWeights (a b : ℝ) : Fin 2 → ℝ :=
  fun k => if k = 0 then a else b

private def twoOperators (A C : Operator) : Fin 2 → Operator :=
  fun k => if k = 0 then A else C

private theorem affineState_mix (B : Fin 15 → Operator) (q r : Coord) {a b : ℝ}
    (hab : a + b = 1) :
    affineState B (a • q + b • r) =
      mixture (twoWeights a b) (twoOperators (affineState B q) (affineState B r)) := by
  ext i j
  simp only [affineState, mixture, twoWeights, twoOperators, Fin.sum_univ_two, if_pos rfl, ite_true,
    one_ne_zero, if_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul]
  let d : ℂ := if i = j then (1 : ℂ) / 4 else 0
  have hc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have hc' : (a : ℂ) * d + (b : ℂ) * d = d := by
    rw [← add_mul, hc, one_mul]
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  dsimp [d] at hc'
  linear_combination -hc'

theorem strictDomain_convex (B : Fin 15 → Operator) : Convex ℝ (strictDomain B) := by
  intro q hq r hr a b ha hb hab
  let w := twoWeights a b
  let M := twoOperators (affineState B q) (affineState B r)
  have hw : ∀ k, 0 ≤ w k := by
    intro k
    fin_cases k <;> simp [w, twoWeights, ha, hb]
  have hp : ∃ k, 0 < w k := by
    by_cases h : 0 < a
    · exact ⟨0, by simpa [w, twoWeights] using h⟩
    · have h' : 0 < b := by linarith
      exact ⟨1, by simpa [w, twoWeights] using h'⟩
  have hM : ∀ k, positiveDefinite (M k) := by
    intro k
    fin_cases k <;> simp [M, twoOperators, hq.1, hr.1]
  have hMT : ∀ k, positiveDefinite (partialTranspose (M k)) := by
    intro k
    fin_cases k <;> simp [M, twoOperators, hq.2, hr.2]
  change positiveDefinite (affineState B (a • q + b • r)) ∧
    positiveDefinite (partialTranspose (affineState B (a • q + b • r)))
  rw [affineState_mix B q r hab]
  exact ⟨mixture_positiveDefinite hw hM hp,
    partialTranspose_mixture w M ▸ mixture_positiveDefinite hw hMT hp⟩

end Vienna08
