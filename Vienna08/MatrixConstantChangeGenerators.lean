module
public import Vienna08.FractionCoordinateAutomorphism
public import Mathlib.Data.Matrix.Mul

@[expose] public section
open Matrix
open scoped BigOperators
namespace Vienna08
variable {F E I : Type*} [Field F] [Field E] [Algebra F E] [Fintype I] [DecidableEq I]

theorem matrixEntries_adjoin_right_constant_le (Y : Matrix I I E) (P : Matrix I I F) :
    Algebra.adjoin F (Set.range (fun k : I×I => (Y*P.map (algebraMap F E)) k.1 k.2)) ≤
      Algebra.adjoin F (Set.range (fun k : I×I => Y k.1 k.2)) := by
  apply Algebra.adjoin_le
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change (Y*P.map (algebraMap F E)) i j ∈ _
  rw [Matrix.mul_apply]
  apply Subalgebra.sum_mem
  intro k _
  apply Subalgebra.mul_mem
  · exact Algebra.subset_adjoin ⟨(i,k),rfl⟩
  · exact (Algebra.adjoin F _).algebraMap_mem (P k j)

/-- An invertible right change with base-field entries preserves the
fundamental matrix's actual generated coordinate ring. -/
theorem matrixEntries_adjoin_right_constant (Y : Matrix I I E) (P Q : Matrix I I F)
    (hPQ : P*Q=1) :
    Algebra.adjoin F (Set.range (fun k : I×I => Y k.1 k.2)) =
      Algebra.adjoin F (Set.range (fun k : I×I => (Y*P.map (algebraMap F E)) k.1 k.2)) := by
  apply le_antisymm _ (matrixEntries_adjoin_right_constant_le Y P)
  have h : Y*P.map (algebraMap F E)*Q.map (algebraMap F E)=Y := by
    rw [Matrix.mul_assoc,← Matrix.map_mul,hPQ]
    have h₁ : (1 : Matrix I I F).map (algebraMap F E) = 1 := by exact Matrix.map_one (n:=I) (f:=algebraMap F E) (map_zero _) (map_one _)
    rw [h₁,Matrix.mul_one]
  have hh := matrixEntries_adjoin_right_constant_le (Y*P.map (algebraMap F E)) Q
  rwa [h] at hh

#print axioms matrixEntries_adjoin_right_constant
end Vienna08
