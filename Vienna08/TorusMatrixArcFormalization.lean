module
public import Vienna08.TorusFormalWord

@[expose] public section
open Matrix Polynomial
open scoped LaurentPolynomial BigOperators
namespace Vienna08
variable {I B : Type*} [Fintype I] [DecidableEq I] [CommRing B]

noncomputable def torusLaurentMatrixArc (P Q : Matrix I I ℂ) (v : I → ℤ) :
    Matrix I I ℂ[T;T⁻¹] :=
  P.map LaurentPolynomial.C * diagonal (fun i => LaurentPolynomial.T (v i)) *
    Q.map LaurentPolynomial.C

theorem torusLaurentMatrixArc_eval (P Q : Matrix I I ℂ) (v : I → ℤ)
    (f : ℂ →+* B) (u : Bˣ) :
    (torusLaurentMatrixArc P Q v).map (LaurentPolynomial.eval₂ f u) =
      P.map f * diagonal (fun i => (↑(u^(v i)) : B)) * Q.map f := by
  rw [torusLaurentMatrixArc,Matrix.map_mul,Matrix.map_mul]
  have hP : (P.map LaurentPolynomial.C).map (LaurentPolynomial.eval₂ f u) = P.map f := by
    ext i j
    simp [Matrix.map_apply,LaurentPolynomial.eval₂_C]
  have hQ : (Q.map LaurentPolynomial.C).map (LaurentPolynomial.eval₂ f u) = Q.map f := by
    ext i j
    simp [Matrix.map_apply,LaurentPolynomial.eval₂_C]
  have hD : (diagonal (fun i => LaurentPolynomial.T (v i))).map (LaurentPolynomial.eval₂ f u) =
      diagonal (fun i => (↑(u^(v i)) : B)) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.map_apply,diagonal_apply,h,LaurentPolynomial.eval₂_T]
  rw [hP,hQ,hD]

noncomputable def torusLaurentMatrixEvaluation (P Q : Matrix I I ℂ) (v : I → ℤ) :
    MvPolynomial (I×I) ℂ →+* ℂ[T;T⁻¹] :=
  MvPolynomial.eval₂Hom (LaurentPolynomial.C : ℂ →+* ℂ[T;T⁻¹])
    (fun i : I×I => (torusLaurentMatrixArc P Q v) i.1 i.2)

theorem torusLaurentMatrixEvaluation_comp (P Q : Matrix I I ℂ) (v : I → ℤ)
    (f : ℂ →+* B) (u : Bˣ) :
      (LaurentPolynomial.eval₂ f u).comp (torusLaurentMatrixEvaluation P Q v) =
        MvPolynomial.eval₂Hom f (fun i : I×I =>
          (P.map f*diagonal (fun j => (↑(u^(v j)) : B))*Q.map f) i.1 i.2) := by
    ext a
    · simp [torusLaurentMatrixEvaluation]
    · simp [torusLaurentMatrixEvaluation]
      exact congrArg (fun M : Matrix I I B => M a.1 a.2) (torusLaurentMatrixArc_eval P Q v f u)

/-- Matrix torus identities hold over an arbitrary coefficient algebra
and every unit, in particular over the actual formal parameter chart. -/
theorem torus_conjugateMatrixArc_formal_equations (P Q : Matrix I I ℂ) (v : I → ℤ)
    (p : MvPolynomial (I×I) ℂ)
    (h : ∀ q : ℂˣ, MvPolynomial.eval (fun i : I×I =>
      (P*diagonal (fun j => (↑(q^(v j)) : ℂ))*Q) i.1 i.2) p = 0)
    (f : ℂ →+* B) (u : Bˣ) :
    p.eval₂ f (fun i : I×I =>
      (P.map f * diagonal (fun j => (↑(u^(v j)) : B)) * Q.map f) i.1 i.2) = 0 := by
  have h0 : torusLaurentMatrixEvaluation P Q v p = 0 := by
    apply laurent_eq_zero_of_eval_on_units
    intro q
    change ((LaurentPolynomial.eval₂ (RingHom.id ℂ) q).comp
      (torusLaurentMatrixEvaluation P Q v)) p = 0
    rw [torusLaurentMatrixEvaluation_comp P Q v (RingHom.id ℂ) q]
    simpa [Matrix.map_id] using h q
  change (MvPolynomial.eval₂Hom f (fun i : I×I =>
    (P.map f * diagonal (fun j => (↑(u^(v j)) : B)) * Q.map f) i.1 i.2)) p = 0
  rw [← torusLaurentMatrixEvaluation_comp P Q v f u,RingHom.comp_apply,h0,map_zero]

#print axioms torus_conjugateMatrixArc_formal_equations
end Vienna08
