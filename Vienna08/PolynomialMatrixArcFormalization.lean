module
public import Vienna08.MatrixTangentAlgebraicDirections
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
open Polynomial Matrix NormedSpace
open scoped PowerSeries BigOperators
namespace Vienna08
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Specialization of a polynomial matrix identity to a formal power series,
obtained from actual equalities at every complex parameter. -/
theorem polynomialMatrixArc_formal_equations
    (D : Matrix I I ℂ[X]) (p : MvPolynomial (I × I) ℂ)
    (h : ∀ t : ℂ, MvPolynomial.eval (fun i : I×I => (D.map (Polynomial.eval t)) i.1 i.2) p = 0) :
    p.eval₂ PowerSeries.C (fun i : I×I => (D i.1 i.2 : ℂ⟦X⟧)) = 0 := by
  let H := MvPolynomial.eval₂Hom Polynomial.C (fun i : I×I => D i.1 i.2)
  have hzero : H p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    letI : Infinite ℂ := CharZero.infinite ℂ
    convert (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)
    ext t
    have he : (evalRingHom t).comp H =
        MvPolynomial.eval (fun i : I×I => (D.map (Polynomial.eval t)) i.1 i.2) := by
      ext a <;> simp [H]
    change Polynomial.eval t (H p) = 0 ↔ _
    rw [show Polynomial.eval t (H p) = _ from RingHom.congr_fun he p,h]
    simp
  have hl : coeToPowerSeries.ringHom.comp H =
      MvPolynomial.eval₂Hom PowerSeries.C (fun i : I×I => (D i.1 i.2 : ℂ⟦X⟧)) := by
    ext a <;> simp [H,coeToPowerSeries.ringHom_apply]
  change (MvPolynomial.eval₂Hom PowerSeries.C (fun i : I×I => (D i.1 i.2 : ℂ⟦X⟧))) p = 0
  rw [← hl,RingHom.comp_apply,hzero,map_zero]

/-- An actual nilpotent matrix orbit has regular formal entries satisfying
all complex polynomial equations of the orbit. -/
theorem nilpotent_conjugateMatrixArc_formal_equations
    (P Q N : Matrix I I ℂ) {m : ℕ} (hm : N^m=0)
    (hPQ : P*Q=1) (hQP : Q*P=1) (p : MvPolynomial (I × I) ℂ)
    (h : ∀ t : ℂ, MvPolynomial.eval (fun k : I×I => exp (t • (P*N*Q)) k.1 k.2) p = 0) :
    let D := P.map (Polynomial.C : ℂ →+* ℂ[X]) * nilpotentExpPolynomial N m *
      Q.map (Polynomial.C : ℂ →+* ℂ[X])
    p.eval₂ PowerSeries.C (fun i : I×I => (D i.1 i.2 : ℂ⟦X⟧)) = 0 := by
  dsimp
  apply polynomialMatrixArc_formal_equations
  intro t
  have he : (P.map (Polynomial.C : ℂ →+* ℂ[X]) * nilpotentExpPolynomial N m *
      Q.map (Polynomial.C : ℂ →+* ℂ[X])).map (Polynomial.eval t) =
      P * exp (t • N) * Q := by
    change (_ : Matrix I I ℂ[X]).map (Polynomial.evalRingHom t) = _
    rw [Matrix.map_mul,Matrix.map_mul]
    have hN : (nilpotentExpPolynomial N m).map (Polynomial.evalRingHom t) = exp (t • N) :=
      nilpotentExpPolynomial_evaluation N hm t
    have hP : (P.map (Polynomial.C : ℂ →+* ℂ[X])).map (Polynomial.evalRingHom t) = P := by
      ext i j
      simp [Matrix.map_apply]
    have hQ : (Q.map (Polynomial.C : ℂ →+* ℂ[X])).map (Polynomial.evalRingHom t) = Q := by
      ext i j
      simp [Matrix.map_apply]
    rw [hN,hP,hQ]
  rw [he,← matrix_exp_conj_of_inverse _ _ _ hPQ hQP]
  exact h t

#print axioms nilpotent_conjugateMatrixArc_formal_equations
end Vienna08
