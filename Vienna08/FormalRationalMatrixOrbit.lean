module
public import Vienna08.FormalTorusRationalParameter
public import Vienna08.FormalMatrixFirstOrder

@[expose] public section
open Matrix Polynomial
open scoped PowerSeries LaurentSeries RatFunc
namespace Vienna08

variable {E I : Type*} [Field E] [Fintype I]

/-- A formal matrix has a rational chart if its entries are actual
rational functions under the canonical Laurent embedding. -/
def formalMatrixRational (A : Matrix I I E⟦X⟧) : Prop :=
  ∃ Q : Matrix I I (RatFunc E), Q.map (algebraMap _ E⸨X⸩) =
    A.map (algebraMap _ E⸨X⸩)

theorem formalMatrixRational_of_entry (A : Matrix I I E⟦X⟧)
    (h : ∀ i j, ∃ q : RatFunc E, (q : E⸨X⸩) = (A i j : E⸨X⸩)) :
    formalMatrixRational A := by
  choose q hq using h
  exact ⟨q,Matrix.ext hq⟩

theorem formalMatrixRational_mul {A B : Matrix I I E⟦X⟧}
    (hA : formalMatrixRational A) (hB : formalMatrixRational B) :
    formalMatrixRational (A*B) := by
  rcases hA with ⟨P,hP⟩
  rcases hB with ⟨Q,hQ⟩
  exact ⟨P*Q,by rw [Matrix.map_mul,Matrix.map_mul,hP,hQ]⟩

theorem polynomialPowerSeries_coe_rational (p : Polynomial E) :
    ∃ q : RatFunc E, (q : E⸨X⸩) = ((p : E⟦X⟧) : E⸨X⸩) :=
  ⟨p,(RatFunc.coe_coe p).symm⟩

theorem formalMatrixRational_C (A : Matrix I I E) :
    formalMatrixRational (A.map PowerSeries.C) := by
  apply formalMatrixRational_of_entry
  intro i j
  have h := polynomialPowerSeries_coe_rational (Polynomial.C (A i j))
  simpa only [Matrix.map_apply,Polynomial.coe_C] using h

theorem formalMatrixRational_polynomial (A : Matrix I I (Polynomial E)) :
    formalMatrixRational (A.map Polynomial.coeToPowerSeries.ringHom) := by
  apply formalMatrixRational_of_entry
  intro i j
  exact polynomialPowerSeries_coe_rational (A i j)

theorem formalMatrixRational_torusDiagonal [DecidableEq I] (v : I → ℤ) :
    formalMatrixRational (diagonal (fun i =>
      (↑((formal_torus_parameter E)^v i) : E⟦X⟧))) := by
  apply formalMatrixRational_of_entry
  intro i j
  by_cases h : i=j
  · subst j
    simpa only [diagonal_apply_eq] using formal_torus_parameter_zpow_rational E (v i)
  · exact ⟨0,by simp [diagonal_apply,h]⟩

theorem formalMatrixRational_algebraic {A : Matrix I I E⟦X⟧}
    (h : formalMatrixRational A) (i j : I) : IsAlgebraic (RatFunc E) (A i j : E⸨X⸩) := by
  obtain ⟨Q,hQ⟩ := h
  have hx : algebraMap (RatFunc E) E⸨X⸩ (Q i j) = (A i j : E⸨X⸩) :=
    congrArg (fun B : Matrix I I E⸨X⸩ => B i j) hQ
  rw [← hx]
  exact isAlgebraic_algebraMap (A:=E⸨X⸩) (Q i j)

#print axioms formalMatrixRational_algebraic
end Vienna08
