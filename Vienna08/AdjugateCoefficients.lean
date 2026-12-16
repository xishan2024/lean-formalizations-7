module

public import Vienna08.FiberRestricted
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

open scoped BigOperators Polynomial
open Matrix Polynomial

namespace Vienna08

noncomputable def affinePencil {n : ℕ} (H J : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  (X : ℝ[X]) • J.map C + H.map C

set_option maxRecDepth 2048 in
theorem affinePencil_adjugate_degree_le {n : ℕ}
    (H J : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i j : Fin (n+1)) : ((affinePencil H J).adjugate i j).natDegree ≤ n := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix (n := n)]
  have hp : (affinePencil H J).submatrix j.succAbove i.succAbove =
      (X : ℝ[X]) • (J.submatrix j.succAbove i.succAbove).map C +
        (H.submatrix j.succAbove i.succAbove).map C := by
    ext u v
    rfl
  rw [hp]
  calc
    _ ≤ (natDegree ((-1 : ℝ[X]) ^ (j.val + i.val))) +
          natDegree (det ((X : ℝ[X]) • (J.submatrix j.succAbove i.succAbove).map C +
            (H.submatrix j.succAbove i.succAbove).map C)) := natDegree_mul_le
    _ ≤ n := by
      have hsign : natDegree ((-1 : ℝ[X]) ^ (j.val + i.val)) = 0 := by
        exact Nat.eq_zero_of_le_zero (by
          calc
            _ ≤ (j.val + i.val) * natDegree (-1 : ℝ[X]) := natDegree_pow_le
            _ = 0 := by simp)
      rw [hsign, zero_add]
      have hd := natDegree_det_X_add_C_le
        (J.submatrix j.succAbove i.succAbove) (H.submatrix j.succAbove i.succAbove)
      rw [Fintype.card_fin] at hd
      exact hd

noncomputable def adjugateMotion (H J : Matrix (Fin 15) (Fin 15) ℝ)
    (a : Coord) (i : Fin 15) : ℝ[X] :=
  ∑ j, (affinePencil H J).adjugate i j * C (a j)

theorem adjugateMotion_degree_le (H J : Matrix (Fin 15) (Fin 15) ℝ)
    (a : Coord) (i : Fin 15) : (adjugateMotion H J a i).natDegree ≤ 14 := by
  unfold adjugateMotion
  refine natDegree_sum_le_of_forall_le Finset.univ _ ?_
  intro j _
  exact natDegree_mul_le.trans (by simpa using affinePencil_adjugate_degree_le (n := 14) H J i j)

noncomputable def adjugateCoefficient (H J : Matrix (Fin 15) (Fin 15) ℝ)
    (a : Coord) (j : Fin 15) (i : Fin 15) : ℝ :=
  (adjugateMotion H J a i).coeff j.val

theorem eval_affinePencil (H J : Matrix (Fin 15) (Fin 15) ℝ) (t : ℝ) :
    (evalRingHom t).mapMatrix (affinePencil H J) = H + t • J := by
  ext i j
  simp [affinePencil, Matrix.smul_apply, smul_eq_mul, add_comm]
  exact mul_comm _ _

theorem eval_adjugateMotion (H J : Matrix (Fin 15) (Fin 15) ℝ)
    (a : Coord) (i : Fin 15) (t : ℝ) :
    (adjugateMotion H J a i).eval t = ((H + t • J).adjugate.mulVec a) i := by
  have he := (evalRingHom t).map_adjugate (affinePencil H J)
  rw [eval_affinePencil] at he
  unfold adjugateMotion Matrix.mulVec dotProduct
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← he]
  rfl

theorem adjugateMotion_expansion (H J : Matrix (Fin 15) (Fin 15) ℝ)
    (a : Coord) (i : Fin 15) (t : ℝ) :
    ((H + t • J).adjugate.mulVec a) i =
      ∑ j : Fin 15, t ^ j.val * adjugateCoefficient H J a j i := by
  rw [← eval_adjugateMotion, Polynomial.eval_eq_sum_range'
    (show (adjugateMotion H J a i).natDegree < 15 from Nat.lt_succ_of_le
      (adjugateMotion_degree_le H J a i)), ← Fin.sum_univ_eq_sum_range]
  simp [adjugateCoefficient, mul_comm]

theorem adjugateCoefficient_zero (H J : Matrix (Fin 15) (Fin 15) ℝ) :
    adjugateCoefficient H J 0 = 0 := by
  funext j i
  simp [adjugateCoefficient, adjugateMotion]

theorem integral_adjugateMotion_on_scalarFiber (H J : Matrix (Fin 15) (Fin 15) ℝ)
    (a b : Coord) (i : Fin 15) :
    (∫ t in scalarFiber a b, ((H + t • J).adjugate.mulVec a) i) =
      weight a b (adjugateCoefficient H J a) i := by
  simp_rw [adjugateMotion_expansion H J a i]
  refine integral_scalarFiber_eq_weight_all _ (fun ha => ?_) i
  rw [ha, adjugateCoefficient_zero]

end Vienna08
