module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section
open scoped BigOperators
namespace Vienna08
attribute [local instance 2000] Ring.toIntAlgebra

variable {E I J : Type*} [Field E] [Fintype J] [DecidableEq J]

/-- A coordinate-normalized basis of a differential-stable finite-dimensional
subspace is absolutely constant in every coordinate. -/
theorem differential_stable_normalized_basis_constant
    (D : Derivation ℤ E E) (U : Submodule E (I → E))
    (b : Module.Basis J E U) (pivot : J → I)
    (hnorm : ∀ j k, (b k : I → E) (pivot j) = if j = k then 1 else 0)
    (hstable : ∀ x ∈ U, (fun i => D (x i)) ∈ U) :
    ∀ j i, D ((b j : I → E) i) = 0 := by
  classical
  have hre (x : U) (j : J) : (x : I → E) (pivot j) = b.repr x j := by
    let l : U →ₗ[E] E := (LinearMap.proj (pivot j)).comp U.subtype
    have h := congrArg l (b.sum_repr x)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    change (∑ k, b.repr x k * (b k : I → E) (pivot j)) = (x : I → E) (pivot j) at h
    simp only [hnorm,mul_ite,mul_one,mul_zero] at h
    simpa [eq_comm] using h.symm
  intro j i
  let z : U := ⟨fun i => D ((b j : I → E) i),hstable _ (b j).property⟩
  have hz (k : J) : b.repr z k = 0 := by
    rw [← hre]
    change D ((b j : I → E) (pivot k)) = 0
    rw [hnorm]
    split <;> simp
  have he : z = 0 := b.repr.injective (by ext k; simp [hz])
  exact congrArg (fun x : U => (x : I → E) i) he


universe u

/-- Any subspace in a finite coordinate space admits a basis normalized at
a subset of the original coordinates, by selecting a dual basis from those
coordinate functionals. -/
theorem exists_normalized_coordinate_basis {ι : Type u} [Fintype ι]
    (U : Submodule E (ι → E)) :
    ∃ (κ : Type u) (pivot : κ → ι), Function.Injective pivot ∧
      ∃ b : Module.Basis κ E U, ∀ j k,
        (j = k → (b k : ι → E) (pivot j) = 1) ∧
        (j ≠ k → (b k : ι → E) (pivot j) = 0) := by
  classical
  let l (i : ι) : Module.Dual E U := (LinearMap.proj i).comp U.subtype
  let B := (Pi.basisFun E ι).dualBasis
  have hB (i : ι) : B i = LinearMap.proj i := by
    ext x
    simp [B]
  have hJ : Set.range l = U.subtype.dualMap '' Set.range B := by
    rw [← Set.range_comp]
    congr 1
    funext i
    rw [Function.comp_apply,hB]
    rfl
  have htop : Submodule.span E (Set.range l) = ⊤ := by
    rw [hJ,← Submodule.map_span,B.span_eq,Submodule.map_top,LinearMap.range_eq_top]
    exact LinearMap.dualMap_surjective_of_injective U.injective_subtype
  obtain ⟨κ, p, hp, hspan, hli⟩ := exists_linearIndependent' E l
  letI : Finite κ := Finite.of_injective p hp
  let d : Module.Basis κ E (Module.Dual E U) :=
    Module.Basis.mk hli (by rw [hspan,htop])
  let v := Module.evalEquiv E U
  let b : Module.Basis κ E U := d.dualBasis.map v.symm
  refine ⟨κ,p,hp,b,fun j k => ?_⟩
  have hd : d j = l (p j) := Module.Basis.mk_apply _ _ _
  have hl : (b k : ι → E) (p j) = if j = k then 1 else 0 := by
    change (l (p j)) (v.symm (d.dualBasis k)) = _
    rw [← hd]
    change v (v.symm (d.dualBasis k)) (d j) = _
    rw [LinearEquiv.apply_symm_apply,Module.Basis.dualBasis_apply_self]
  rw [hl]
  constructor
  · intro h
    simp [h]
  · intro h
    simp [h]


/-- Every finite-coordinate differential-stable subspace admits a basis
whose entries are in the absolute constant field. -/
theorem differential_stable_space_has_constant_basis {ι : Type u} [Fintype ι]
    {K : Type*} [Field K] [Algebra K E]
    (D : Derivation ℤ E E) (U : Submodule E (ι → E))
    (hconstant : ∀ x : E, D x = 0 → x ∈ (algebraMap K E).range)
    (hstable : ∀ x ∈ U, (fun i => D (x i)) ∈ U) :
    ∃ (κ : Type u) (b : Module.Basis κ E U),
      ∀ j i, (b j : ι → E) i ∈ (algebraMap K E).range := by
  classical
  obtain ⟨κ,p,hp,b,hb⟩ := exists_normalized_coordinate_basis U
  letI : Finite κ := Finite.of_injective p hp
  letI : Fintype κ := Fintype.ofFinite κ
  have hnorm (j k : κ) : (b k : ι → E) (p j) = if j = k then 1 else 0 := by
    by_cases h : j = k
    · rw [if_pos h]; exact (hb j k).1 h
    · rw [if_neg h]; exact (hb j k).2 h
  exact ⟨κ,b,fun j i => hconstant _ (differential_stable_normalized_basis_constant D U b p hnorm hstable j i)⟩

#print axioms differential_stable_normalized_basis_constant
#print axioms exists_normalized_coordinate_basis
#print axioms differential_stable_space_has_constant_basis
end Vienna08
