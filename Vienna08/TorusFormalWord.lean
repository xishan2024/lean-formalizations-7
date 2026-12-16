module
public import Vienna08.MatrixTangentTorusOrbit
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
open Polynomial
open scoped LaurentPolynomial
namespace Vienna08
open LaurentPolynomial

/-- Laurent polynomial functions on the complex multiplicative group
separate Laurent polynomials. Clear finitely many negative powers. -/
theorem laurent_eq_zero_of_eval_on_units {f : ℂ[T;T⁻¹]}
    (h : ∀ q : ℂˣ, eval₂ (RingHom.id ℂ) q f = 0) : f = 0 := by
  obtain ⟨n,p,hp⟩ := f.exists_T_pow
  have hpoly (x : ℂ) (hx : x ≠ 0) : p.eval x = 0 := by
    let q := Units.mk0 x hx
    have H := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) q) hp
    rw [eval₂_toLaurent,map_mul,h,zero_mul] at H
    exact H
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    letI : Infinite ℂ := CharZero.infinite ℂ
    apply ((Set.infinite_univ : (Set.univ : Set ℂ).Infinite).sdiff (Set.finite_singleton 0)).mono
    intro x hx
    exact hpoly x (by simpa only [Set.mem_singleton_iff] using hx.2)
  have h0 : f*T (n:ℤ) = 0 := by simpa [hp0] using hp.symm
  have hz := congrArg (fun x : ℂ[T;T⁻¹] => x*T (-(n:ℤ))) h0
  simpa only [mul_assoc,← T_add,add_neg_cancel,T_zero,mul_one,zero_mul] using hz

noncomputable def torusLaurentWord {I : Type*} (v : I → ℤ) :
    MvPolynomial I ℂ →+* ℂ[T;T⁻¹] :=
  MvPolynomial.eval₂Hom (LaurentPolynomial.C : ℂ →+* ℂ[T;T⁻¹])
    (fun i => LaurentPolynomial.T (v i))

theorem torusLaurentWord_eval₂ {I B : Type*} [CommRing B]
    (v : I → ℤ) (f : ℂ →+* B) (u : Bˣ) :
      (LaurentPolynomial.eval₂ f u).comp (torusLaurentWord v) =
        MvPolynomial.eval₂Hom f (fun i => (↑(u^(v i)) : B)) := by
    ext a' <;> simp [torusLaurentWord,LaurentPolynomial.eval₂_T]

/-- A single Laurent-monomial word satisfying a polynomial on every complex
unit satisfies it after substitution of any unit in any coefficient algebra.
This applies in particular to the unit (1+s) of the formal series ring. -/
theorem torus_polynomial_identity_all_units {I B : Type*} [CommRing B]
    (f : ℂ →+* B) (v : I → ℤ) (p : MvPolynomial I ℂ)
    (h : ∀ q : ℂˣ, MvPolynomial.eval (fun i => (↑(q^(v i)) : ℂ)) p = 0)
    (u : Bˣ) :
    p.eval₂ f (fun i => (↑(u^(v i)) : B)) = 0 := by
  have h0 : torusLaurentWord v p = 0 := by
    apply laurent_eq_zero_of_eval_on_units
    intro q
    change ((LaurentPolynomial.eval₂ (RingHom.id ℂ) q).comp (torusLaurentWord v)) p = 0
    rw [torusLaurentWord_eval₂ v (RingHom.id ℂ) q]
    exact h q
  change (MvPolynomial.eval₂Hom f (fun i => (↑(u^(v i)) : B))) p = 0
  rw [← torusLaurentWord_eval₂ v f u,RingHom.comp_apply,h0,map_zero]

#print axioms torus_polynomial_identity_all_units
end Vienna08
