module

public import Vienna08.DensityBound

@[expose] public section

open scoped BigOperators

namespace Vienna08

noncomputable def maximallyMixed : Operator :=
  fun i j => if i = j then (1 : ℂ) / 4 else 0

theorem affineState_zero (B : Fin 15 → Operator) :
    affineState B 0 = maximallyMixed := by
  ext i j
  simp [affineState, maximallyMixed]

theorem partiallyTransposed_mixed :
    partialTranspose maximallyMixed = maximallyMixed := by
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  simp [partialTranspose, maximallyMixed, Prod.mk.injEq, eq_comm]

theorem mixed_expectation (ψ : Basis → ℂ) :
    expectation maximallyMixed ψ = ∑ i, Complex.normSq (ψ i) / 4 := by
  unfold expectation
  have hf (i : Basis) :
    (∑ j, star (ψ i) * maximallyMixed i j * ψ j) =
      (star (ψ i) * ψ i) / 4 := by
    simp [maximallyMixed, mul_ite, ite_mul, Finset.sum_ite_eq', eq_comm]
    ring
  simp_rw [hf]
  change Complex.reAddGroupHom (∑ i : Basis, star (ψ i) * ψ i / 4) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (star (ψ i)) (ψ i)]
  change (((ψ i) * (starRingEnd ℂ) (ψ i)) / 4).re = _
  rw [Complex.mul_conj]
  norm_num [Complex.div_re]

theorem mixed_positiveDefinite : positiveDefinite maximallyMixed := by
  constructor
  · rw [← affineState_zero pauliBasis]
    exact affinePauli_hermitian 0
  · intro ψ hψ
    rw [mixed_expectation]
    apply Finset.sum_pos' (fun _ _ => div_nonneg (Complex.normSq_nonneg _) (by norm_num))
    have h : ∃ i, ψ i ≠ 0 := by
      by_contra! h
      exact hψ (funext h)
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_univ _, div_pos (Complex.normSq_pos.mpr hi) (by norm_num)⟩

theorem strictDomain_zero (B : Fin 15 → Operator) :
    0 ∈ strictDomain B := by
  change positiveDefinite (affineState B 0) ∧ positiveDefinite (partialTranspose (affineState B 0))
  rw [affineState_zero, partiallyTransposed_mixed]
  exact ⟨mixed_positiveDefinite, mixed_positiveDefinite⟩

end Vienna08
