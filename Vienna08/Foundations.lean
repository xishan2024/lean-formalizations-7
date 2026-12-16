module

public import Mathlib.Tactic.Ring
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Matrix.Basic

@[expose] public section


open scoped BigOperators
open ComplexConjugate

namespace Vienna08

abbrev Qubit := Fin 2
abbrev Basis := Qubit × Qubit
abbrev Operator := Matrix Basis Basis ℂ

def hermitian (A : Operator) : Prop :=
  ∀ i j, A j i = star (A i j)

def expectation (A : Operator) (ψ : Basis → ℂ) : ℝ :=
  ((∑ i, ∑ j, star (ψ i) * A i j * ψ j) : ℂ).re

def positiveSemidefinite (A : Operator) : Prop :=
  hermitian A ∧ ∀ ψ : Basis → ℂ, 0 ≤ expectation A ψ

def positiveDefinite (A : Operator) : Prop :=
  hermitian A ∧ ∀ ψ : Basis → ℂ, ψ ≠ 0 → 0 < expectation A ψ

def isDensity (A : Operator) : Prop :=
  positiveSemidefinite A ∧ (∑ i, A i i) = 1

def partialTranspose (A : Operator) : Operator :=
  fun i j => A (i.1, j.2) (j.1, i.2)

def isPPT (A : Operator) : Prop :=
  isDensity A ∧ positiveSemidefinite (partialTranspose A)

def isStrictPPT (A : Operator) : Prop :=
  (∑ i, A i i) = 1 ∧ positiveDefinite A ∧ positiveDefinite (partialTranspose A)

theorem partialTranspose_involution (A : Operator) :
    partialTranspose (partialTranspose A) = A := rfl

theorem partialTranspose_diagonal (A : Operator) (i : Basis) :
    partialTranspose A i i = A i i := rfl

def productProjector (a b : Qubit → ℂ) : Operator :=
  fun i j => (a i.1 * b i.2) * star (a j.1 * b j.2)

theorem partialTranspose_preserves_hermitian {A : Operator} (h : hermitian A) :
    hermitian (partialTranspose A) := by
  intro i j
  exact h (i.1, j.2) (j.1, i.2)

theorem partialTranspose_preserves_trace (A : Operator) :
    (∑ i, partialTranspose A i i) = ∑ i, A i i := rfl

theorem partialTranspose_productProjector (a b : Qubit → ℂ) :
    partialTranspose (productProjector a b) =
    productProjector a (fun j => star (b j)) := by
  ext i j
  simp only [partialTranspose, productProjector, star_mul, star_star]
  ring

theorem productProjector_hermitian (a b : Qubit → ℂ) :
    hermitian (productProjector a b) := by
  intro i j
  simp only [productProjector, star_mul, star_star]

theorem productProjector_positiveSemidefinite (a b : Qubit → ℂ) :
    positiveSemidefinite (productProjector a b) := by
  refine ⟨productProjector_hermitian a b, ?_⟩
  intro ψ
  let amp : ℂ := ∑ i : Basis, star (ψ i) * (a i.1 * b i.2)
  have hconj : (∑ j : Basis, star (a j.1 * b j.2) * ψ j) = star amp := by
    change _ = (starRingEnd ℂ) (∑ i : Basis, star (ψ i) * (a i.1 * b i.2))
    rw [map_sum]
    simp only [map_mul, starRingEnd_apply, star_mul, star_star]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsplit :
      (∑ i : Basis, ∑ j : Basis, star (ψ i) * productProjector a b i j * ψ j) =
        amp * (∑ j : Basis, star (a j.1 * b j.2) * ψ j) := by
    unfold amp
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [productProjector]
    ring
  rw [expectation, hsplit, hconj]
  change 0 ≤ (amp * (starRingEnd ℂ) amp).re
  rw [Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg amp

def unitVector (a : Qubit → ℂ) : Prop :=
  (∑ i, star (a i) * a i) = 1

theorem productProjector_trace (a b : Qubit → ℂ)
    (ha : unitVector a) (hb : unitVector b) :
    (∑ i, productProjector a b i i) = 1 := by
  change (∑ i, star (a i) * a i) = 1 at ha
  change (∑ i, star (b i) * b i) = 1 at hb
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : Qubit, ∑ j : Qubit, productProjector a b (i,j) (i,j)) =
        ∑ i : Qubit, (star (a i) * a i) * ∑ j : Qubit, star (b j) * b j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [productProjector, star_mul]
      ring
    _ = 1 := by rw [hb]; simpa only [mul_one] using ha

theorem productProjector_isPPT (a b : Qubit → ℂ)
    (ha : unitVector a) (hb : unitVector b) :
    isPPT (productProjector a b) := by
  refine ⟨⟨productProjector_positiveSemidefinite a b, productProjector_trace a b ha hb⟩, ?_⟩
  rw [partialTranspose_productProjector]
  exact productProjector_positiveSemidefinite a (fun j => star (b j))

/-- Finite convex mixtures of normalized pure product projectors.
    The equivalence with PPT in this dimension is a separate target. -/
def isSeparable (A : Operator) : Prop :=
  ∃ (n : ℕ) (weight : Fin n → ℝ) (a b : Fin n → Qubit → ℂ),
    (∀ t, 0 ≤ weight t) ∧ (∑ t, weight t) = 1 ∧
    (∀ t, unitVector (a t) ∧ unitVector (b t)) ∧
    ∀ i j, A i j = ∑ t, (weight t : ℂ) * productProjector (a t) (b t) i j

def mixture {n : ℕ} (w : Fin n → ℝ) (A : Fin n → Operator) : Operator :=
  fun i j => ∑ k, (w k : ℂ) * A k i j

theorem partialTranspose_mixture {n : ℕ} (w : Fin n → ℝ) (A : Fin n → Operator) :
    partialTranspose (mixture w A) = mixture w (fun k => partialTranspose (A k)) := rfl

theorem expectation_mixture {n : ℕ} (w : Fin n → ℝ) (A : Fin n → Operator)
    (ψ : Basis → ℂ) :
    expectation (mixture w A) ψ = ∑ k, w k * expectation (A k) ψ := by
  have hC :
      (∑ i : Basis, ∑ j : Basis, star (ψ i) * mixture w A i j * ψ j) =
      ∑ k : Fin n, (w k : ℂ) * ∑ i : Basis, ∑ j : Basis, star (ψ i) * A k i j * ψ j := by
    let f (i j : Basis) (k : Fin n) : ℂ :=
      star (ψ i) * ((w k : ℂ) * A k i j) * ψ j
    calc
      (∑ i : Basis, ∑ j : Basis, star (ψ i) * mixture w A i j * ψ j) =
          ∑ i : Basis, ∑ j : Basis, ∑ k : Fin n, f i j k := by
            simp only [f, mixture, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Basis, ∑ k : Fin n, ∑ j : Basis, f i j k := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Basis, ∑ j : Basis, f i j k := Finset.sum_comm
      _ = ∑ k : Fin n, (w k : ℂ) * ∑ i : Basis, ∑ j : Basis, star (ψ i) * A k i j * ψ j := by
        simp only [Finset.mul_sum, f]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  unfold expectation
  rw [hC]
  change Complex.reAddGroupHom _ = _
  rw [map_sum]
  simp

theorem mixture_positiveSemidefinite {n : ℕ} {w : Fin n → ℝ} {A : Fin n → Operator}
    (hw : ∀ k, 0 ≤ w k) (hA : ∀ k, positiveSemidefinite (A k)) :
    positiveSemidefinite (mixture w A) := by
  constructor
  · intro i j
    change (∑ k, (w k : ℂ) * A k j i) = (starRingEnd ℂ) (∑ k, (w k : ℂ) * A k i j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_apply]
    rw [(hA k).1 i j]
    have hreal : star ((w k : ℝ) : ℂ) = (w k : ℂ) := Complex.conj_ofReal (w k)
    rw [hreal]
  · intro ψ
    rw [expectation_mixture]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) ((hA k).2 ψ)

theorem positiveDefinite_positiveSemidefinite {A : Operator}
    (h : positiveDefinite A) : positiveSemidefinite A := by
  refine ⟨h.1, ?_⟩
  intro ψ
  by_cases hp : ψ = 0
  · simp [hp, expectation]
  · exact (h.2 ψ hp).le

theorem mixture_positiveDefinite {n : ℕ} {w : Fin n → ℝ} {A : Fin n → Operator}
    (hw : ∀ k, 0 ≤ w k) (hA : ∀ k, positiveDefinite (A k))
    (hpos : ∃ k, 0 < w k) :
    positiveDefinite (mixture w A) := by
  refine ⟨(mixture_positiveSemidefinite hw (fun k => positiveDefinite_positiveSemidefinite (hA k))).1, ?_⟩
  intro ψ hψ
  rw [expectation_mixture]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (hw k) ((hA k).2 ψ hψ).le) ?_
  obtain ⟨k, hk⟩ := hpos
  exact ⟨k, Finset.mem_univ k, mul_pos hk ((hA k).2 ψ hψ)⟩

theorem separable_isPPT {A : Operator} (h : isSeparable A) : isPPT A := by
  obtain ⟨n, w, a, b, hw, hwSum, huv, hA⟩ := h
  let B : Fin n → Operator := fun k => productProjector (a k) (b k)
  have hAmix : A = mixture w B := by
    ext i j
    exact hA i j
  have hb : ∀ k, isPPT (B k) := by
    intro k
    exact productProjector_isPPT _ _ (huv k).1 (huv k).2
  rw [hAmix]
  refine ⟨⟨mixture_positiveSemidefinite hw (fun k => (hb k).1.1), ?_⟩, ?_⟩
  · simp only [mixture]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp_rw [show ∀ k, (∑ i, B k i i) = 1 from fun k => (hb k).1.2, mul_one]
    change (∑ k : Fin n, Complex.ofRealHom (w k)) = 1
    rw [← map_sum Complex.ofRealHom, hwSum]
    exact Complex.ofReal_one
  · rw [partialTranspose_mixture]
    exact mixture_positiveSemidefinite hw (fun k => (hb k).2)

end Vienna08
