module
public import Vienna08.FormalDifferentialOrbitLift
public import Vienna08.FormalOrbitMixedDerivative
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
open scoped Differential
namespace Vienna08
attribute [local instance 2000] Ring.toIntAlgebra

variable {K E B : Type*} [Field K] [Field E] [CommRing B] [Algebra K E]
  [Differential E] [Differential B]

/-- Differential compatibility can be checked on a generating tuple and
its base, even when the destination is the power-series ring rather than a field. -/
theorem orbit_differential_compatible_on_generated_field (e : E →+* B)
    (S : Set E) (hb : ∀ a : K, (e (algebraMap K E a))′ = e ((algebraMap K E a)′))
    (hS : ∀ x ∈ S, (e x)′ = e x′)
    {x : E} (hx : x ∈ IntermediateField.adjoin K S) : (e x)′ = e x′ := by
  let L : IntermediateField K E :=
    { carrier := {x | (e x)′ = e x′}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := by intro a b ha hb; dsimp at ha hb ⊢; simp only [map_add,ha,hb]
      mul_mem' := by
        intro a b ha hb
        dsimp at ha hb ⊢
        simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,ha,hb]
      inv_mem' := by
        intro a ha
        dsimp at ha ⊢
        by_cases h0 : a = 0
        · simp [h0]
        have h1 : e a * e a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h0,map_one]
        have h1' : a*a⁻¹=1 := mul_inv_cancel₀ h0
        rw [formal_orbit_derivation_invertible Differential.deriv h1,
          formal_orbit_derivation_invertible Differential.deriv h1',map_mul,map_neg,map_pow,ha]
      algebraMap_mem' := hb }
  exact (IntermediateField.adjoin_le_iff.mpr hS : IntermediateField.adjoin K S ≤ L) hx

#print axioms orbit_differential_compatible_on_generated_field
end Vienna08
