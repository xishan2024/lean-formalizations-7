module
public import Vienna08.DifferentialFundamentalMatrixRatio
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
open Matrix
namespace Vienna08

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Equality of derivations descends through all field operations:
generators and the coefficient field suffice. -/
theorem relativeDerivation_generatedExt (D d : Derivation ℤ E E) (S : Set E)
    (hb : ∀ b : F,D (algebraMap F E b)=d (algebraMap F E b))
    (hS : ∀ x ∈ S,D x=d x)
    (hgen : IntermediateField.adjoin F S=⊤) : D=d := by
  let L : IntermediateField F E :=
    { carrier := {x | D x=d x}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := by intro a b ha hb; change D a=d a at ha; change D b=d b at hb; simp [ha,hb]
      mul_mem' := by
        intro a b ha hb
        change D a=d a at ha
        change D b=d b at hb
        change D (a*b)=d (a*b)
        rw [Derivation.leibniz,Derivation.leibniz,ha,hb]
      inv_mem' := by
        intro a ha
        change D a=d a at ha
        change D a⁻¹=d a⁻¹
        rw [Derivation.leibniz_inv,Derivation.leibniz_inv,ha]
      algebraMap_mem' := hb }
  have hh : IntermediateField.adjoin F S ≤ L := IntermediateField.adjoin_le_iff.mpr hS
  rw [hgen] at hh
  ext x
  exact hh trivial

#print axioms relativeDerivation_generatedExt
end Vienna08
