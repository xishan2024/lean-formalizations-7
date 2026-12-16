module
public import Vienna08.LaurentCoeffAutomorphism
public import Vienna08.FormalSeriesRatFuncDescent

@[expose] public section
open scoped LaurentSeries PowerSeries RatFunc Polynomial nonZeroDivisors
namespace Vienna08
variable {E F : Type*} [Field E] [Field F]

/-- Explicit rational chart map induced by a coefficient field embedding. -/
noncomputable def ratCoefficientMap (e : E →+* F) : RatFunc E →+* RatFunc F :=
  IsFractionRing.lift (g := (algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom e))
    ((IsFractionRing.injective F[X] (RatFunc F)).comp (Polynomial.map_injective e e.injective))

theorem ratCoefficientMap_polynomial (e : E →+* F) (p : E[X]) :
    ratCoefficientMap e (algebraMap E[X] (RatFunc E) p) =
      algebraMap F[X] (RatFunc F) (p.map e) :=
  IsFractionRing.lift_algebraMap _ p

theorem laurentCoefficientMap_ratFunc (e : E →+* F) (q : RatFunc E) :
    laurentCoefficientMap e (algebraMap (RatFunc E) E⸨X⸩ q) =
      algebraMap (RatFunc F) F⸨X⸩ (ratCoefficientMap e q) := by
  have hc : (laurentCoefficientMap e).comp (algebraMap (RatFunc E) E⸨X⸩) =
      (algebraMap (RatFunc F) F⸨X⸩).comp (ratCoefficientMap e) := by
    apply IsFractionRing.ringHom_ext (A:=E[X])
    intro p
    change laurentCoefficientMap e ((p : RatFunc E) : E⸨X⸩) =
      ((ratCoefficientMap e (algebraMap E[X] (RatFunc E) p)) : F⸨X⸩)
    rw [ratCoefficientMap_polynomial, ← RatFunc.coe_coe, laurentCoefficientMap_powerSeries]
    rw [show algebraMap F[X] (RatFunc F) (p.map e) = (p.map e : RatFunc F) by rfl,
      ← RatFunc.coe_coe]
    congr 1
    apply PowerSeries.ext
    intro n
    simp [Polynomial.coeff_coe,PowerSeries.coeff_map]
  exact RingHom.congr_fun hc q

/-- Actual algebraic Laurent branches stay algebraic after coefficient
transport, not merely at the designated evaluation point. -/
theorem laurentCoefficientMap_isAlgebraic (e : E →+* F) {z : E⸨X⸩}
    (h : IsAlgebraic (RatFunc E) z) :
    IsAlgebraic (RatFunc F) (laurentCoefficientMap e z) :=
  h.ringHom_of_comp_eq (ratCoefficientMap e) (laurentCoefficientMap e)
    (ratCoefficientMap e).injective (RingHom.ext fun q => (laurentCoefficientMap_ratFunc e q).symm)

#print axioms laurentCoefficientMap_isAlgebraic
end Vienna08
