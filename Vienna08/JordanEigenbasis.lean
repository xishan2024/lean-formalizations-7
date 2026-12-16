module
public import Mathlib.LinearAlgebra.JordanChevalley
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
open Module Set
namespace Vienna08

variable {K V : Type*} [Field K] [IsAlgClosed K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A commuting Jordan–Chevalley decomposition with an actual eigenbasis
for the semisimple part. -/
theorem exists_commuting_Jordan_eigenbasis (A : Module.End K V) :
    ∃ (N S : Module.End K V), IsNilpotent N ∧ A=S+N ∧ Commute S N ∧
      ∃ (t : Set V) (B : Module.Basis t K V) (a : t → K), ∀ i, S (B i)=a i • B i := by
  classical
  obtain ⟨N,hN,S,hS,hn,hs,hA⟩ := Module.End.exists_isNilpotent_isSemisimple (f:=A)
  have hC : Commute S N :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hN
      ((Algebra.commute_of_mem_adjoin_self hS).symm))
  let U : Set V := ⋃ μ : K, (S.eigenspace μ : Set V)
  have hU : ⊤ ≤ Submodule.span K U := by
    have hh : Submodule.span K U = ⊤ := by
      rw [show U=⋃ μ:K,(S.eigenspace μ : Set V) from rfl,Submodule.span_iUnion]
      simp only [Submodule.span_eq]
      exact hs.iSup_eigenspace_eq_top
    rw [hh]
  let B := Module.Basis.ofSpan hU
  have hBU : Set.range B ⊆ U := by
    rw [Module.Basis.range_ofSpan]
    exact LinearIndepOn.extend_subset _ _
  have he (i) : ∃ a : K, S (B i)=a • B i := by
    obtain ⟨μ,hμ⟩ := Set.mem_iUnion.mp (hBU (Set.mem_range_self i))
    exact ⟨μ,Module.End.mem_eigenspace_iff.mp hμ⟩
  choose a ha using he
  exact ⟨N,S,hn,by simpa only [add_comm] using hA,hC,_,B,a,ha⟩

end Vienna08
