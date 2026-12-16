module
public import Vienna08.SeparableOrbitAlgebraicity
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
namespace Vienna08
variable {K F E B : Type*} [Field K] [Field F] [Field E] [Field B]
  [Algebra K B] [Algebra F E]

/-- A generated field has algebraic image in the orbit chart once each base
coefficient and generating ordinate has algebraic image. -/
theorem orbit_algebraic_on_generated_field (e : E →+* B)
    (S : Set E) (hbase : ∀ a : F, IsAlgebraic K (e (algebraMap F E a)))
    (hgen : ∀ x ∈ S, IsAlgebraic K (e x))
    {x : E} (hx : x ∈ IntermediateField.adjoin F S) : IsAlgebraic K (e x) := by
  let L : IntermediateField F E :=
    { carrier := {x | IsAlgebraic K (e x)}
      zero_mem' := by simpa only [Set.mem_ofPred_eq,map_zero] using (isAlgebraic_zero : IsAlgebraic K (0:B))
      one_mem' := by simpa only [Set.mem_ofPred_eq,map_one] using (isAlgebraic_one : IsAlgebraic K (1:B))
      add_mem' := by intro a b ha hb; simpa only [Set.mem_ofPred_eq,map_add] using ha.add hb
      mul_mem' := by intro a b ha hb; simpa only [Set.mem_ofPred_eq,map_mul] using ha.mul hb
      inv_mem' := by intro a ha; simpa only [Set.mem_ofPred_eq,map_inv₀] using ha.inv
      algebraMap_mem' := hbase }
  exact (IntermediateField.adjoin_le_iff.mpr hgen : IntermediateField.adjoin F S ≤ L) hx

#print axioms orbit_algebraic_on_generated_field
end Vienna08
