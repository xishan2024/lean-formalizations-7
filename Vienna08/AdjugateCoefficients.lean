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

noncomputable def adjugateMotion {n : ℕ} (H J : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  ∑ j, (affinePencil H J).adjugate i j * C (a j)

theorem adjugateMotion_degree_le {n : ℕ} (H J : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (a : Fin (n+1) → ℝ) (i : Fin (n+1)) : (adjugateMotion H J a i).natDegree ≤ n := by
  unfold adjugateMotion
  refine natDegree_sum_le_of_forall_le Finset.univ _ ?_
  intro j _
  exact natDegree_mul_le.trans (by simpa using affinePencil_adjugate_degree_le (n := n) H J i j)

noncomputable def adjugateCoefficient {n : ℕ}
    (H J : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (j i : Fin n) : ℝ :=
  (adjugateMotion H J a i).coeff j.val

theorem eval_affinePencil {n : ℕ} (H J : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (evalRingHom t).mapMatrix (affinePencil H J) = H + t • J := by
  ext i j
  simp [affinePencil, Matrix.smul_apply, smul_eq_mul, add_comm]
  exact mul_comm _ _

theorem eval_map_adjugate_mulVec_generic {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ[X]) (a : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (∑ j, M.adjugate i j * C (a j)).eval t =
      (((evalRingHom t).mapMatrix M).adjugate.mulVec a) i := by
  unfold Matrix.mulVec dotProduct
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hj : (M.adjugate i j).eval t = ((evalRingHom t).mapMatrix M).adjugate i j :=
    congrArg (fun m : Matrix (Fin n) (Fin n) ℝ => m i j) ((evalRingHom t).map_adjugate M)
  exact congrArg (fun x : ℝ => x * a j) hj

theorem eval_adjugateMotion {n : ℕ} (H J : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (adjugateMotion H J a i).eval t = ((H + t • J).adjugate.mulVec a) i :=
  (eval_map_adjugate_mulVec_generic (affinePencil H J) a i t).trans
    (congrArg (fun m : Matrix (Fin n) (Fin n) ℝ => (m.adjugate.mulVec a) i)
      (eval_affinePencil H J t))

theorem eq_sum_fin_of_eq_eval {n : ℕ} (p : ℝ[X]) (t x : ℝ)
    (he : p.eval t = x) (hp : p.natDegree < n) :
    x = ∑ j : Fin n, t ^ j.val * p.coeff j.val := by
  rw [← he, Polynomial.eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem adjugateMotion_expansion {n : ℕ} (H J : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (a : Fin (n+1) → ℝ) (i : Fin (n+1)) (t : ℝ) :
    ((H + t • J).adjugate.mulVec a) i =
      ∑ j : Fin (n+1), t ^ j.val * adjugateCoefficient H J a j i :=
  eq_sum_fin_of_eq_eval (adjugateMotion H J a i) t _ (eval_adjugateMotion H J a i t)
    (Nat.lt_succ_of_le (adjugateMotion_degree_le H J a i))

theorem adjugateCoefficient_zero {n : ℕ} (H J : Matrix (Fin n) (Fin n) ℝ) :
    adjugateCoefficient H J 0 = 0 := by
  funext j i
  simp [adjugateCoefficient, adjugateMotion]

theorem adjugateCoefficient_of_eq_zero {n : ℕ} (H J : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (ha : a = 0) : adjugateCoefficient H J a = 0 :=
  (congrArg (adjugateCoefficient H J) ha).trans (adjugateCoefficient_zero H J)

theorem scalarFiber_integral_of_coefficients {a b : Coord}
    (f : ℝ → ℝ) (c : Fin 15 → Coord) (hzero : a = 0 → c = 0) (i : Fin 15)
    (he : ∀ t : ℝ, f t = ∑ j : Fin 15, t ^ j.val * c j i) :
    (∫ t in scalarFiber a b, f t) = weight a b c i :=
  (congrArg (fun g : ℝ → ℝ => ∫ t in scalarFiber a b, g t) (funext he)).trans
    (integral_scalarFiber_eq_weight_all c hzero i)

theorem integral_adjugateMotion_on_scalarFiber (H J : Matrix (Fin 15) (Fin 15) ℝ)
    (a b : Coord) (i : Fin 15) :
    (∫ t in scalarFiber a b, ((H + t • J).adjugate.mulVec a) i) =
      weight a b (adjugateCoefficient H J a) i :=
  scalarFiber_integral_of_coefficients (fun t : ℝ => ((H + t • J).adjugate.mulVec a) i)
    (adjugateCoefficient H J a)
    (adjugateCoefficient_of_eq_zero H J a)
    i (fun t => adjugateMotion_expansion (n := 14) H J a i t)

end Vienna08
