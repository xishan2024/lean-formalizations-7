module

public import Vienna08.TracePairing

@[expose] public section

open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.Operator
open Matrix

namespace Vienna08

theorem rank_two_le_of_hermitian_traceless {V : Operator} (hV : V.IsHermitian)
    (ht : V.trace = 0) (hne : V ≠ 0) : 2 ≤ V.rank := by
  classical
  by_contra! hl
  have hr : Fintype.card {i // hV.eigenvalues i ≠ 0} ≤ 1 := by
    rw [← hV.rank_eq_card_non_zero_eigs]
    omega
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h => hne (hV.eigenvalues_eq_zero_iff.mp h))
  have hi' : hV.eigenvalues i ≠ 0 := hi
  have hz : ∀ j : Basis, j ≠ i → hV.eigenvalues j = 0 := by
    intro j hj
    by_contra h
    exact hj (congrArg Subtype.val ((Fintype.card_le_one_iff.mp hr) ⟨j,h⟩ ⟨i,hi'⟩))
  rw [hV.trace_eq_sum_eigenvalues] at ht
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hz j hj]) (by simp)] at ht
  exact hi' (Complex.ofReal_eq_zero.mp ht)

theorem trace_resolventHessian_pos_rank_three {A R V : Operator}
    (hA : A.PosSemidef) (hrank : 3 ≤ A.rank) (hR : R.PosDef)
    (hV : V.IsHermitian) (ht : V.trace = 0) (hne : V ≠ 0) :
    0 < (A * (R * V * R * V * R)).trace.re := by
  let S := CFC.sqrt A
  let U := CFC.sqrt R
  let B := U * V * R * S
  let Y := R * V * R * V * R
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hU : U.PosSemidef := (CFC.sqrt_nonneg R).posSemidef
  have hSS : S * S = A := by simpa only [S, pow_two] using CFC.sq_sqrt A hA.nonneg
  have hUU : U * U = R := by
    simpa only [U, pow_two] using CFC.sq_sqrt R hR.posSemidef.nonneg
  have hQ : Bᴴ * B = S * Y * S := by
    simp only [B, Y, Matrix.conjTranspose_mul, hS.isHermitian.eq, hU.isHermitian.eq,
      hR.isHermitian.eq, hV.eq]
    calc
      _ = S * R * V * (U * U) * V * R * S := by noncomm_ring
      _ = S * (R * V * R * V * R) * S := by rw [hUU]; noncomm_ring
  have htrace : (Bᴴ * B).trace = (A * Y).trace := by
    rw [hQ, Matrix.trace_mul_comm (S * Y) S, ← Matrix.mul_assoc, hSS]
  have hp : 0 ≤ (A * Y).trace := trace_mul_psd_nonneg hA
    (resolventHessian_psd hR.posSemidef hV)
  suffices hpos : 0 < (A * Y).trace from (Complex.pos_iff.mp hpos).1
  refine lt_of_le_of_ne hp (Ne.symm ?_)
  intro hz
  have hB : B = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (htrace.trans hz)
  have hX : V * R * A = 0 := by
    have h : U * B * S = 0 := by rw [hB, mul_zero, zero_mul]
    have h' : R * (V * R * A) = 0 := by
      calc
        _ = (U * U) * V * R * (S * S) := by rw [hUU,hSS]; noncomm_ring
        _ = U * B * S := by dsimp [B]; noncomm_ring
        _ = 0 := h
    have h'' := congrArg (fun X => R⁻¹ * X) h'
    change R⁻¹ * (R * (V * R * A)) = R⁻¹ * 0 at h''
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit),
      one_mul, mul_zero] at h''
    exact h''
  have hle := Matrix.rank_mul_ge (V * R) A
  rw [hX, Matrix.rank_zero, Matrix.rank_mul_eq_left_of_isUnit_det R V
    ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit)] at hle
  have hc : Fintype.card Basis = 4 := by norm_num [Basis, Qubit]
  have hv := rank_two_le_of_hermitian_traceless hV ht hne
  omega

end Vienna08
