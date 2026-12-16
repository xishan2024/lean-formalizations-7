module
public import Vienna08.DifferentialRelationConstantDescent

@[expose] public section
open scoped BigOperators Differential
namespace Vienna08
universe u
variable {K E B T : Type*} [Field K] [Field E] [CommRing B] [CommRing T]
  [Algebra K E] [Algebra E B] [Algebra E T] [Differential E] [Differential B]
  [DifferentialAlgebra E B] {I : Type u} [Fintype I]

/-- A specialization preserving every constant-coefficient relation
preserves every relation after passage to the differential coefficient field. -/
theorem differential_relation_specialization
    (v : I → B) (w : I → T) (hv : ∀ i, (v i)′ = 0)
    (hc : ∀ a : E, a′ = 0 → a ∈ (algebraMap K E).range)
    (h : ∀ a : I → K,
      (fun i => algebraMap K E (a i)) ∈ finiteRelationSubspace (E:=E) v →
      (fun i => algebraMap K E (a i)) ∈ finiteRelationSubspace (E:=E) w) :
    finiteRelationSubspace (E:=E) v ≤ finiteRelationSubspace (E:=E) w := by
  classical
  obtain ⟨ι,b,hb⟩ := differential_constant_relations_have_constant_basis v hv hc
  have hbase (j : ι) : (b j).val ∈ finiteRelationSubspace (E:=E) w := by
    choose a ha using hb j
    have he : (fun i => algebraMap K E (a i)) = (b j).val := funext ha
    rw [← he]
    apply h
    rw [he]
    exact (b j).property
  intro x hx
  let z : finiteRelationSubspace (E:=E) v := ⟨x,hx⟩
  have H (y : finiteRelationSubspace (E:=E) v) :
      y.val ∈ finiteRelationSubspace (E:=E) w := by
    have hall : ∀ q ∈ Submodule.span E (Set.range b), q.val ∈ finiteRelationSubspace (E:=E) w := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨i,rfl⟩ := hq
        exact hbase i
      | zero => exact (finiteRelationSubspace (E:=E) w).zero_mem
      | add q r _ _ hq hr => exact (finiteRelationSubspace (E:=E) w).add_mem hq hr
      | smul e q _ hq => exact (finiteRelationSubspace (E:=E) w).smul_mem e hq
    exact hall y (b.span_eq.symm ▸ Submodule.mem_top)
  exact H z

#print axioms differential_relation_specialization
end Vienna08
