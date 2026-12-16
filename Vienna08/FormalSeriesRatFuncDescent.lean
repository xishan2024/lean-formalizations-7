module
public import Vienna08.FormalSeriesPolynomialDescent
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section
open Polynomial
open scoped PowerSeries LaurentSeries Polynomial RatFunc
namespace Vienna08
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem formalSeries_polynomial_aeval_laurent {F : Type*} [Field F]
    (p : F[X][X]) (g : F⟦X⟧) :
    aeval (g : F⸨X⸩) p =
      algebraMap F⟦X⟧ F⸨X⸩ (p.eval₂ Polynomial.coeToPowerSeries.ringHom g) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1

/-- Algebraicity in a one-parameter Laurent chart descends along an
arbitrary field extension of the coefficients of its power-series germ. -/
theorem formalSeries_ratFunc_algebraicity_descends (g : K⟦X⟧)
    (h : IsAlgebraic (RatFunc E) ((PowerSeries.map (algebraMap K E) g : E⟦X⟧) : E⸨X⸩)) :
    IsAlgebraic (RatFunc K) (g : K⸨X⸩) := by
  obtain ⟨q,hq,hzero⟩ := (IsFractionRing.isAlgebraic_iff E[X] (RatFunc E) E⸨X⸩).mpr h
  rw [formalSeries_polynomial_aeval_laurent] at hzero
  obtain ⟨p,hp,hpzero⟩ := formalSeries_polynomial_relation_descends g q hq
    (by apply IsFractionRing.injective E⟦X⟧ E⸨X⸩; rwa [map_zero])
  apply (IsFractionRing.isAlgebraic_iff K[X] (RatFunc K) K⸨X⸩).mp
  exact ⟨p,hp,by rw [formalSeries_polynomial_aeval_laurent,hpzero,map_zero]⟩

#print axioms formalSeries_ratFunc_algebraicity_descends
end Vienna08
