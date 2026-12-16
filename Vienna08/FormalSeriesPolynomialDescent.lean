module
public import Vienna08.FormalSeriesBivariateDescent

@[expose] public section
open Polynomial
open scoped BigOperators PowerSeries Polynomial
namespace Vienna08
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Descend any polynomial equation with polynomial-in-parameter
coefficients. The single rectangle is chosen to contain all supports. -/
theorem formalSeries_polynomial_relation_descends (g : K⟦X⟧)
    (q : E[X][X]) (hq : q ≠ 0)
    (h : q.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.map (algebraMap K E) g) = 0) :
    ∃ p : K[X][X], p ≠ 0 ∧ p.eval₂ Polynomial.coeToPowerSeries.ringHom g = 0 := by
  classical
  let n := q.natDegree + 1
  let m := (Finset.range n).sup (fun j => (q.coeff j).natDegree) + 1
  let a : Fin m × Fin n → E := fun ij => (q.coeff ij.2).coeff ij.1
  have hj (j : Fin n) : q.coeff (j : ℕ) =
      ∑ i : Fin m, monomial (i : ℕ) (a (i,j)) := by
    change q.coeff (j : ℕ) = ∑ i : Fin m, monomial (i : ℕ) ((q.coeff j).coeff i)
    have hlt : (q.coeff j).natDegree < m :=
      Nat.lt_succ_of_le (Finset.le_sup (s:=Finset.range n)
        (f:=fun k => (q.coeff k).natDegree) (Finset.mem_range.mpr j.isLt))
    exact (as_sum_range' _ _ hlt).trans
      (Fin.sum_univ_eq_sum_range (fun i => monomial i ((q.coeff j).coeff i)) m).symm
  have hq' : q = ∑ j : Fin n, monomial (j : ℕ)
      (∑ i : Fin m, monomial (i : ℕ) (a (i,j))) := by
    calc
      q = ∑ j : Fin n, monomial (j : ℕ) (q.coeff j) := by
        exact (as_sum_range q).trans
          (Fin.sum_univ_eq_sum_range (fun j => monomial j (q.coeff j)) n).symm
      _ = _ := Finset.sum_congr rfl fun j _ => congrArg (monomial (j : ℕ)) (hj j)
  have ha : ∃ i, a i ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hq
    rw [hq']
    simp [hn]
  apply formalSeries_bivariate_polynomial_descends g a ha
  rwa [hq',evaluate_polynomial_of_bivariate_array] at h

#print axioms formalSeries_polynomial_relation_descends
end Vienna08
