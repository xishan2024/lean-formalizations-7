module
public import Vienna08.DifferentialStableCoordinateBasis
public import Mathlib.RingTheory.Derivation.DifferentialRing

@[expose] public section
open scoped BigOperators Differential
namespace Vienna08
universe u
variable {E B : Type*} [Field E] [CommRing B] [Algebra E B]

/-- Coefficient vectors of the relations among a given finite family. -/
noncomputable def finiteRelationSubspace {ι : Type u} [Fintype ι] (v : ι → B) :
    Submodule E (ι → E) :=
  LinearMap.ker (∑ i, (LinearMap.toSpanSingleton E B (v i)).comp (LinearMap.proj i))

theorem mem_finiteRelationSubspace {ι : Type u} [Fintype ι] {v : ι → B} {a : ι → E} :
    a ∈ finiteRelationSubspace v ↔ ∑ i, algebraMap E B (a i) * v i = 0 := by
  rw [finiteRelationSubspace,LinearMap.mem_ker,LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply,
    Algebra.smul_def]

/-- If the family itself consists of differential constants, the relation
space descends to constants even when the ambient differential algebra is
not a field (for example a tensor-product coordinate algebra). -/
theorem differential_constant_relations_have_constant_basis
    {K : Type*} [Field K] [Algebra K E] [Differential E] [Differential B]
    [DifferentialAlgebra E B] {ι : Type u} [Fintype ι] (v : ι → B)
    (hv : ∀ i, (v i)′ = 0)
    (hc : ∀ a : E, a′ = 0 → a ∈ (algebraMap K E).range) :
    ∃ (κ : Type u) (b : Module.Basis κ E (finiteRelationSubspace v)),
      ∀ j i, (b j).val i ∈ (algebraMap K E).range := by
  apply differential_stable_space_has_constant_basis Differential.deriv _ hc
  intro a ha
  have ha' := mem_finiteRelationSubspace.mp ha
  have hD := congrArg Differential.deriv ha'
  simp only [map_sum,Derivation.leibniz,smul_eq_mul,hv,mul_zero,zero_add,
    DifferentialAlgebra.deriv_algebraMap,map_zero] at hD
  exact mem_finiteRelationSubspace.mpr (by simpa only [mul_comm] using hD)

#print axioms differential_constant_relations_have_constant_basis
end Vienna08
