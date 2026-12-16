module
public import Vienna08.RankThreeCurvature
public import Mathlib.Data.Matrix.ColumnRowPartitioned
@[expose] public section
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.Operator
open Matrix
namespace Vienna08

theorem resolventEnergy_zero_implies_annihilation {A R V : Operator}
    (hA : A.PosSemidef) (hR : R.PosDef) (hV : V.IsHermitian)
    (hzre : (A * (R * V * R * V * R)).trace.re = 0) :
    V * R * A = 0 := by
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
  have hz : (A * Y).trace = 0 :=
    Complex.ext hzre (by simpa using (Complex.nonneg_iff.mp hp).2.symm)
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
  exact hX

theorem trace_two_resolventEnergies_pos {A R S V : Operator}
    (hA : A.PosSemidef) (hR : R.PosDef) (hS : S.PosDef)
    (hrank : 3 ≤ (Matrix.fromCols (R*A) (S*A)).rank)
    (hV : V.IsHermitian) (ht : V.trace = 0) (hne : V ≠ 0) :
    0 < (A*(R*V*R*V*R)).trace.re + (A*(S*V*S*V*S)).trace.re := by
  have hp (U : Operator) (hU : U.PosDef) :
      0 ≤ (A*(U*V*U*V*U)).trace.re :=
    (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hA
      (resolventHessian_psd hU.posSemidef hV))).1
  by_contra! hn
  have h₁ := resolventEnergy_zero_implies_annihilation hA hR hV
    (by linarith [hp R hR, hp S hS])
  have h₂ := resolventEnergy_zero_implies_annihilation hA hS hV
    (by linarith [hp R hR, hp S hS])
  have hz : V * Matrix.fromCols (R*A) (S*A) = 0 := by
    rw [Matrix.mul_fromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, h₂]
    ext i (j|j) <;> rfl
  have hle := Matrix.rank_mul_ge V (Matrix.fromCols (R*A) (S*A))
  rw [hz, Matrix.rank_zero] at hle
  have hc : Fintype.card Basis = 4 := by norm_num [Basis,Qubit]
  have hv := rank_two_le_of_hermitian_traceless hV ht hne
  omega

end Vienna08
