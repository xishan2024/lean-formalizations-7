module
public import Vienna08.LaurentCoefficientRatFunc
public import Vienna08.RationalLaurentDerivative
public import Vienna08.ParameterExchange
public import Vienna08.LiouvillianAdditiveObstruction

@[expose] public section
open scoped LaurentSeries PowerSeries RatFunc Differential Polynomial
open HahnSeries Polynomial
namespace Vienna08
set_option maxHeartbeats 1000000
attribute [local instance 2000] Ring.toIntAlgebra
variable {E : Type*} [Field E] [CharZero E]

/-- Actual derivative along the parameter of the Laurent chart. -/
noncomputable def laurentOrbitParameterDerivation (E : Type*) [Field E] [CharZero E] :
    Derivation ℤ E⸨X⸩ E⸨X⸩ :=
  Derivation.mk' (LaurentSeries.derivative E).toAddMonoidHom.toIntLinearMap
    (fun a b => laurentDerivative_mul a b)

@[simp] theorem laurentOrbitParameterDerivation_C (a : E) :
    laurentOrbitParameterDerivation E (HahnSeries.C a) = 0 := by
  change LaurentSeries.derivative E ((HahnSeries.C a : E⸨X⸩)) = 0
  rw [← PowerSeries.coe_C,laurentDerivative_coe_powerSeries,
    PowerSeries.derivative_C,PowerSeries.coe_zero]

@[simp] theorem laurentOrbitParameterDerivation_X :
    laurentOrbitParameterDerivation E ((PowerSeries.X : E⟦X⟧) : E⸨X⸩) = 1 := by
  change LaurentSeries.derivative E ((PowerSeries.X : E⟦X⟧) : E⸨X⸩) = 1
  rw [laurentDerivative_coe_powerSeries,PowerSeries.derivative_X,PowerSeries.coe_one]

theorem laurentOrbitParameter_constants {f : E⸨X⸩}
    (hf : laurentOrbitParameterDerivation E f = 0) :
    f = HahnSeries.C (f.coeff 0) := by
  ext n
  by_cases h : n = 0
  · subst n
    simp [HahnSeries.C]
  · have hn := congrArg (fun s : E⸨X⸩ => s.coeff (n-1)) hf
    change (LaurentSeries.derivative E f).coeff (n-1) = _ at hn
    rw [laurent_derivative_coeff,show n-1+1=n by omega,HahnSeries.coeff_zero] at hn
    have hn0 : (n : E) ≠ 0 := by exact_mod_cast h
    have hz : f.coeff n = 0 := (mul_eq_zero.mp hn).resolve_left hn0
    simp [HahnSeries.C,h,hz]

theorem laurentOrbitParameter_algebraic_constant {f : E⸨X⸩} (h : IsAlgebraic E f) :
    f = HahnSeries.C (f.coeff 0) := by
  letI : Differential E⸨X⸩ := ⟨laurentOrbitParameterDerivation E⟩
  apply laurentOrbitParameter_constants
  apply algebraic_deriv_zero_of_const_coeffs h
  intro a
  rw [LaurentSeries.algebraMap_apply]
  exact laurentOrbitParameterDerivation_C a

theorem laurentOrbit_X_transcendental :
    Transcendental E ((PowerSeries.X : E⟦X⟧) : E⸨X⸩) := by
  letI : Differential E⸨X⸩ := ⟨laurentOrbitParameterDerivation E⟩
  intro h
  have hc := laurentOrbitParameter_algebraic_constant h
  have ht := congrArg (laurentOrbitParameterDerivation E) hc
  rw [laurentOrbitParameterDerivation_C,laurentOrbitParameterDerivation_X] at ht
  exact one_ne_zero ht

theorem laurentOrbitParameter_ratFunc_to_adjoin {z : E⸨X⸩} (h : IsAlgebraic (RatFunc E) z) :
    IsAlgebraic (Algebra.adjoin E ({((PowerSeries.X : E⟦X⟧) : E⸨X⸩)} : Set E⸨X⸩)) z := by
  apply IntermediateField.isAlgebraic_adjoin_iff.mp
  apply isAlgebraic_adjoin_of_ratFunc laurentOrbit_X_transcendental
  have hmap :
      (evalTranscendentalRatFunc ((PowerSeries.X : E⟦X⟧) : E⸨X⸩)
        laurentOrbit_X_transcendental).toRingHom = algebraMap (RatFunc E) E⸨X⸩ := by
    apply IsFractionRing.ringHom_ext (A:=E[X])
    intro p
    change evalTranscendentalRatFunc ((PowerSeries.X : E⟦X⟧) : E⸨X⸩)
      laurentOrbit_X_transcendental (algebraMap E[X] (RatFunc E) p) =
      ((p : RatFunc E) : E⸨X⸩)
    rw [evalTranscendentalRatFunc_polynomial,← RatFunc.coe_coe]
    change aeval (((PowerSeries.X : E⟦X⟧) : E⸨X⸩)) p =
      algebraMap E⟦X⟧ E⸨X⸩ (p : E⟦X⟧)
    rw [← Polynomial.eval₂_C_X_eq_coe,Polynomial.hom_eval₂,Polynomial.aeval_def]
    congr 1
  rw [hmap]
  exact h

#print axioms laurentOrbitParameter_ratFunc_to_adjoin
end Vienna08
