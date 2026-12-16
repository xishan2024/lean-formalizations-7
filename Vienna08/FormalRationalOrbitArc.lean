module
public import Vienna08.FormalOrbitInfinitesimal
public import Vienna08.TranscendentalLogObstruction

@[expose] public section
open Polynomial
open scoped PowerSeries RatFunc nonZeroDivisors
namespace Vienna08
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- A series path through an element transcendental over the coefficient
field allows evaluation of all rational functions, without poles at the origin. -/
theorem formalRationalOrbitArc (y : E) (hy : Transcendental K y) (x : E⟦X⟧)
    (hx : PowerSeries.constantCoeff x = y) :
    ∃ e : RatFunc K →+* E⟦X⟧,
      (∀ q, PowerSeries.constantCoeff (e q) = evalTranscendentalRatFunc y hy q) ∧
      (∀ a : K, e (algebraMap K (RatFunc K) a) = PowerSeries.C (algebraMap K E a)) ∧
      e RatFunc.X = x := by
  let f : K[X] →+* E⟦X⟧ := Polynomial.eval₂RingHom
    (PowerSeries.C.comp (algebraMap K E)) x
  have hred (p : K[X]) : PowerSeries.constantCoeff (f p) = aeval y p := by
    change PowerSeries.constantCoeff (p.eval₂ _ x) = _
    rw [Polynomial.hom_eval₂, hx,Polynomial.aeval_def]
    congr 1
  have hu (p : K[X]⁰) : IsUnit (f p) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,hred]
    apply isUnit_iff_ne_zero.mpr
    exact ((transcendental_iff_injective.mp hy).ne
      (nonZeroDivisors.ne_zero p.property)).trans_eq (map_zero (aeval y))
  let e : RatFunc K →+* E⟦X⟧ := IsLocalization.lift hu
  have hpoly (p : K[X]) : e (algebraMap K[X] (RatFunc K) p) = f p :=
    IsLocalization.lift_eq hu p
  have hmain : PowerSeries.constantCoeff.comp e = (evalTranscendentalRatFunc y hy).toRingHom := by
    apply IsLocalization.ringHom_ext (K[X]⁰)
    apply RingHom.ext
    intro p
    change PowerSeries.constantCoeff (e (algebraMap K[X] (RatFunc K) p)) =
      evalTranscendentalRatFunc y hy (algebraMap K[X] (RatFunc K) p)
    rw [hpoly, hred, evalTranscendentalRatFunc_polynomial]
  refine ⟨e,RingHom.congr_fun hmain,fun a => ?_,?_⟩
  · rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K),hpoly]
    exact eval₂_C _ _
  · rw [← RatFunc.algebraMap_X,hpoly]
    exact eval₂_X _ _

theorem formalRationalOrbitArc_with_velocity (y v : E) (hy : Transcendental K y) :
    ∃ e : RatFunc K →+* E⟦X⟧,
      (∀ q, PowerSeries.constantCoeff (e q) = evalTranscendentalRatFunc y hy q) ∧
      e RatFunc.X = PowerSeries.C y + PowerSeries.C v * PowerSeries.X ∧
      PowerSeries.coeff 1 (e RatFunc.X) = v := by
  obtain ⟨e,he,_,hX⟩ := formalRationalOrbitArc y hy
    (PowerSeries.C y + PowerSeries.C v * PowerSeries.X) (by simp)
  exact ⟨e,he,hX,by rw [hX,map_add,PowerSeries.coeff_C_of_ne_zero (by decide),
    PowerSeries.coeff_C_mul,PowerSeries.coeff_one_X,mul_one,zero_add]⟩

#print axioms formalRationalOrbitArc_with_velocity
end Vienna08
