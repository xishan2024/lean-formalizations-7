module
public import Vienna08.FormalSeriesFiniteRelations

@[expose] public section
open scoped PowerSeries BigOperators Polynomial
namespace Vienna08
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Bounded bivariate polynomial relations between the parameter and a
formal series descend to the original coefficient field without changing
the bounds or evaluating an infinite sum. -/
theorem formalSeries_bivariate_relation_descends (g : K⟦X⟧) {m n : ℕ}
    (a : Fin m × Fin n → E) (ha : ∃ i, a i ≠ 0)
    (h : ∑ i, PowerSeries.C (a i) * ((PowerSeries.X : E⟦X⟧) ^ (i.1 : ℕ) *
      (PowerSeries.map (algebraMap K E) g) ^ (i.2 : ℕ)) = 0) :
    ∃ b : Fin m × Fin n → K, (∃ i, b i ≠ 0) ∧
      ∑ i, PowerSeries.C (b i) * ((PowerSeries.X : K⟦X⟧) ^ (i.1 : ℕ) *
        g ^ (i.2 : ℕ)) = 0 := by
  exact formalSeries_finite_relation_descends
    (fun i : Fin m × Fin n => (PowerSeries.X : K⟦X⟧) ^ (i.1 : ℕ) * g ^ (i.2 : ℕ))
    a ha (by simpa only [map_mul,map_pow,PowerSeries.map_X] using h)

/-- A nontrivial coefficient array does yield a nonzero polynomial in the
ordinate with polynomial coefficients in the parameter. -/
theorem bivariate_polynomial_from_array_ne_zero {m n : ℕ}
    (a : Fin m × Fin n → K) (ha : ∃ i, a i ≠ 0) :
    (∑ j : Fin n, Polynomial.monomial (j : ℕ)
      (∑ i : Fin m, Polynomial.monomial (i : ℕ) (a (i,j)))) ≠ 0 := by
  classical
  obtain ⟨⟨i,j⟩,h⟩ := ha
  intro he
  apply h
  have hj := congrArg (fun p : K[X][X] => p.coeff (j : ℕ)) he
  have hji : (∑ i' : Fin m, Polynomial.monomial (i' : ℕ) (a (i',j))) = 0 := by
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using hj
  have hi := congrArg (fun p : K[X] => p.coeff (i : ℕ)) hji
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using hi

open Polynomial in
theorem evaluate_polynomial_of_bivariate_array (g : K⟦X⟧) {m n : ℕ}
    (a : Fin m × Fin n → K) :
    (∑ j : Fin n, monomial (j : ℕ)
      (∑ i : Fin m, monomial (i : ℕ) (a (i,j)))).eval₂
        coeToPowerSeries.ringHom g =
      ∑ i : Fin m × Fin n, PowerSeries.C (a i) *
        ((PowerSeries.X : K⟦X⟧) ^ (i.1 : ℕ) * g ^ (i.2 : ℕ)) := by
  change (eval₂RingHom coeToPowerSeries.ringHom g)
    (∑ j : Fin n, monomial (j : ℕ)
      (∑ i : Fin m, monomial (i : ℕ) (a (i,j)))) = _
  rw [map_sum,Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro j hj
  change (monomial (j : ℕ) (∑ i : Fin m, monomial (i : ℕ) (a (i,j)))).eval₂ coeToPowerSeries.ringHom g = _
  rw [eval₂_monomial,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,coeToPowerSeries.ringHom_apply,
    coeToPowerSeries.ringHom_apply,coe_C,coe_X,mul_assoc]

/-- A bounded polynomial equation of a series over the enlarged constant
field gives an actual nonzero bivariate polynomial over its smaller field. -/
theorem formalSeries_bivariate_polynomial_descends (g : K⟦X⟧) {m n : ℕ}
    (a : Fin m × Fin n → E) (ha : ∃ i, a i ≠ 0)
    (h : ∑ i, PowerSeries.C (a i) * ((PowerSeries.X : E⟦X⟧) ^ (i.1 : ℕ) *
      (PowerSeries.map (algebraMap K E) g) ^ (i.2 : ℕ)) = 0) :
    ∃ p : K[X][X], p ≠ 0 ∧ p.eval₂ Polynomial.coeToPowerSeries.ringHom g = 0 := by
  obtain ⟨b,hb,hg⟩ := formalSeries_bivariate_relation_descends g a ha h
  refine ⟨_, bivariate_polynomial_from_array_ne_zero b hb, ?_⟩
  rwa [evaluate_polynomial_of_bivariate_array]

#print axioms formalSeries_bivariate_polynomial_descends
end Vienna08
