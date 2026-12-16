module
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section
open Polynomial Differential
namespace Vienna08

variable {K E B : Type*} [Field K] [Field E] [CommRing B] [IsDomain B]
  [Algebra K E] [Differential K] [Differential E] [Differential B]
  [DifferentialAlgebra K E]

/-- A ring map out of a separable field extension commutes with derivations
on algebraic elements if it does so on the coefficient field. -/
theorem separable_orbit_differential_compatibility (e : E →+* B)
    (he : ∀ a : K, (e (algebraMap K E a))′ = e (algebraMap K E a′))
    {x : E} (hx : IsSeparable K x) : (e x)′ = e x′ := by
  letI : Algebra K B := (e.comp (algebraMap K E)).toAlgebra
  letI : DifferentialAlgebra K B := ⟨he⟩
  let p := minpoly K x
  have hmap (q : K[X]) : e (aeval x q) = aeval (e x) q := by
    rw [Polynomial.aeval_def,Polynomial.aeval_def,Polynomial.hom_eval₂]
    rfl
  have hroot : aeval x p = 0 := minpoly.aeval K x
  have hroot' : aeval (e x) p = 0 := by rw [← hmap,hroot,map_zero]
  have hinterior : aeval x (Differential.mapCoeffs p) + aeval x p.derivative * x′ = 0 := by
    rw [← Differential.deriv_aeval_eq,hroot,map_zero]
  have htarget : aeval (e x) (Differential.mapCoeffs p) +
      aeval (e x) p.derivative * (e x)′ = 0 := by
    rw [← Differential.deriv_aeval_eq,hroot',map_zero]
  have htransport := congrArg e hinterior
  rw [map_add,map_mul,hmap,hmap,map_zero] at htransport
  have hd : aeval (e x) p.derivative ≠ 0 := by
    rw [← hmap]
    exact (_root_.map_ne_zero e).2 (hx.aeval_derivative_ne_zero hroot)
  exact mul_left_cancel₀ hd (add_left_cancel (htarget.trans htransport.symm))

#print axioms separable_orbit_differential_compatibility
end Vienna08
