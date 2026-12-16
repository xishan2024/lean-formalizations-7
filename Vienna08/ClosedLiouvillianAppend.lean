module
public import Vienna08.ClosedLiouvillianTower
public import Vienna08.OptimizerLiouvillianBase

@[expose] public section

open Differential
open scoped RatFunc

namespace Vienna08

variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E] [IsAlgClosed E]

theorem derivation_stable_adjoin_singleton (D : Derivation ℤ E E)
    {G : IntermediateField K E} (hG : DerivationStable D G)
    {t : E} (ht : D t ∈ G) :
    DerivationStable D ((IntermediateField.adjoin G ({t} : Set E)).restrictScalars K) := by
  let H := IntermediateField.adjoin G ({t} : Set E)
  intro x hx
  change x ∈ H at hx
  change D x ∈ H
  refine IntermediateField.adjoin_induction G
    (s := ({t} : Set E)) (motive := fun w _ => D w ∈ H) ?_ ?_ ?_ ?_ ?_ hx
  · intro w hw
    have hw' : w = t := Set.mem_singleton_iff.mp hw
    subst w
    exact H.algebraMap_mem (⟨D t,ht⟩ : G)
  · intro a
    exact H.algebraMap_mem (⟨D a,hG a a.2⟩ : G)
  · intro a b ha hb hda hdb
    rw [D.map_add]
    exact H.add_mem hda hdb
  · intro a ha hda
    rw [D.leibniz_inv,smul_eq_mul,pow_two]
    exact H.mul_mem (H.neg_mem (H.mul_mem (H.inv_mem ha) (H.inv_mem ha))) hda
  · intro a b ha hb hda hdb
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact H.add_mem (H.mul_mem ha hdb) (H.mul_mem hb hda)

/-- Extend a closed Liouvillian tower by a primitive whose derivative is
already in its top field, and then take the algebraic closure there. -/
theorem ClosedLiouvillianReach.append_primitive {D : Derivation ℤ E E}
    {F₀ G : IntermediateField K E} (hT : ClosedLiouvillianReach D F₀ G)
    {t : E} (ht : D t ∈ G) :
    ∃ L : IntermediateField K E, G ≤ L ∧ t ∈ L ∧ ClosedLiouvillianReach D F₀ L := by
  by_cases hmem : t ∈ G
  · exact ⟨G,le_rfl,hmem,hT⟩
  letI : IsAlgClosed G := hT.closed
  let H := IntermediateField.adjoin G ({t} : Set E)
  letI : Algebra K H := ((algebraMap G H).comp (algebraMap K G)).toAlgebra
  letI : IsScalarTower K H E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let A := H.restrictScalars K
  let L := (algebraicClosure H E).restrictScalars K
  have hGL : G ≤ L := by
    intro x hx
    apply (mem_algebraicClosure_iff').2
    exact isIntegral_algebraMap (x := (⟨x,H.algebraMap_mem (⟨x,hx⟩ : G)⟩ : H))
  have htL : t ∈ L := by
    apply (mem_algebraicClosure_iff').2
    exact isIntegral_algebraMap (x := (⟨t,IntermediateField.subset_adjoin G _ (Set.mem_singleton _)⟩ : H))
  letI : IsAlgClosed L := IsAlgClosure.isAlgClosed H (K := algebraicClosure H E)
  have hA : DerivationStable D A := derivation_stable_adjoin_singleton D hT.stable ht
  have hL : DerivationStable D L := by
    intro x hx
    letI : Differential E := ⟨D⟩
    letI : Differential H := ⟨restrictFieldDerivation D A hA⟩
    letI : DifferentialAlgebra H E := ⟨fun c => rfl⟩
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_deriv (mem_algebraicClosure_iff.mp hx))
  refine ⟨L,hGL,htL,ClosedLiouvillianReach.step hT hGL hL inferInstance ?_⟩
  letI : Algebra G L := (IntermediateField.inclusion hGL).toAlgebra
  let s : L := ⟨t,htL⟩
  have htTrans : Transcendental G t := fun h => hmem (mem_intermediate_of_isAlgebraic G h)
  haveI : IsScalarTower G L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j := IsScalarTower.toAlgHom G L E
  have hst : Transcendental G s := fun h => htTrans (h.algHom j)
  refine ⟨s,hst,?_,Or.inl ⟨⟨D t,ht⟩,?_⟩⟩
  · intro w
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    apply isAlgebraic_adjoin_of_ratFunc hst
    apply (isAlgebraic_ratFunc_eval_map_iff j hst htTrans).mp
    apply isAlgebraic_ratFunc_of_adjoin htTrans
    exact mem_algebraicClosure_iff.mp w.2
  · rfl

end Vienna08
