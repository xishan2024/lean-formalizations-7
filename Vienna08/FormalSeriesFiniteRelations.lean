module
public import Vienna08.FormalOrbitConstantDescent
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
open scoped PowerSeries BigOperators
namespace Vienna08
variable {K E I : Type*} [Field K] [Field E] [Algebra K E] [Fintype I]

/-- An actual dependence among finitely many power series whose coefficients
are in the smaller field descends through any extension of coefficient fields.
The proof chooses a dual functional detecting a nonzero coefficient of the
relation, and applies it to every coefficient simultaneously. -/
theorem formalSeries_finite_relation_descends
    (f : I → K⟦X⟧) (a : I → E) (ha : ∃ i, a i ≠ 0)
    (h : ∑ i, PowerSeries.C (a i) * PowerSeries.map (algebraMap K E) (f i) = 0) :
    ∃ b : I → K, (∃ i, b i ≠ 0) ∧ ∑ i, PowerSeries.C (b i) * f i = 0 := by
  classical
  obtain ⟨i,hi⟩ := ha
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero K hi
  refine ⟨fun k => φ (a k),⟨i,hφ⟩,PowerSeries.ext fun n => ?_⟩
  have hn := congrArg (PowerSeries.coeff (R:=E) n) h
  simp only [map_sum, PowerSeries.coeff_C_mul,PowerSeries.coeff_map,map_zero] at hn
  have hk := congrArg φ hn
  have ht (j : I) : φ (a j * algebraMap K E (PowerSeries.coeff n (f j))) =
      φ (a j) * PowerSeries.coeff n (f j) := by
    rw [mul_comm (a j),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  simpa only [map_sum,ht,map_zero,PowerSeries.coeff_C_mul] using hk

#print axioms formalSeries_finite_relation_descends
end Vienna08
