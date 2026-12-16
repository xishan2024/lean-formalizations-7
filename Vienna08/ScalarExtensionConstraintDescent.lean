module
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
open scoped BigOperators
namespace Vienna08

/-- A solution over a field extension to any family of constant
homogeneous linear equations is a finite combination of solutions
over the base field. Only the finite number of unknowns is required. -/
theorem scalarExtension_constraint_descent {K E I : Type*}
    [Field K] [Field E] [Algebra K E] [Fintype I]
    (S : Set (I → K)) (w : I → E)
    (hw : ∀ c ∈ S, ∑ i, algebraMap K E (c i)*w i=0) :
    ∃ (A : Finset (Module.Basis.ofVectorSpaceIndex K E)) (a : Module.Basis.ofVectorSpaceIndex K E → E)
      (x : Module.Basis.ofVectorSpaceIndex K E → I → K),
      (∀ j c, c ∈ S → ∑ i,c i*x j i=0) ∧
      ∀ i, w i=∑ j ∈ A, a j*algebraMap K E (x j i) := by
  classical
  let b := Module.Basis.ofVectorSpace K E
  let R := Module.Basis.ofVectorSpaceIndex K E
  let A : Finset R := Finset.univ.biUnion (fun i : I => (b.repr (w i)).support)
  let x (r : R) (i : I) : K := b.repr (w i) r
  have hx (r : R) (c : I → K) (hc : c ∈ S) : ∑ i,c i*x r i=0 := by
    have he : (∑ i, c i • w i) = 0 := by simpa [Algebra.smul_def] using hw c hc
    have hh := congrArg (fun z : E => b.repr z r) he
    change b.coord r (∑ i, c i • w i) = b.coord r 0 at hh
    simpa [x] using hh
  have ha (i : I) : (b.repr (w i)).support ⊆ A :=
    Finset.subset_biUnion_of_mem (fun k : I => (b.repr (w k)).support) (Finset.mem_univ i)
  refine ⟨A,b,x,hx,?_⟩
  intro i
  have hh := b.linearCombination_repr (w i)
  rw [Finsupp.linearCombination_apply] at hh
  change (∑ r ∈ (b.repr (w i)).support, (b.repr (w i)) r • b r) = w i at hh
  have hc := Finset.sum_subset (f:=fun r : R => b r * algebraMap K E (x r i)) (ha i) (by
    intro r _ hr
    rw [show x r i=0 from Finsupp.notMem_support_iff.mp hr,map_zero,mul_zero])
  rw [← hc]
  simpa [x,Algebra.smul_def,mul_comm] using hh.symm

#print axioms scalarExtension_constraint_descent
end Vienna08
