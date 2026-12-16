module
public import Vienna08.ClosedLiouvillianTower
public import Vienna08.AlgebraicDifferentialExtension

@[expose] public section
open scoped Differential
open Differential
namespace Vienna08

variable {L G : Type*} [Field L] [CharZero L] [Field G] [Algebra L G]
  [Differential L] [Differential G] [DifferentialAlgebra L G]

/-- Finitely many algebraic elements of a differential field sit in an
actual finite differential subfield, not just in an abstract copy. -/
theorem finiteDifferentialPair (y z : G) (hy : IsAlgebraic L y) (hz : IsAlgebraic L z) :
    let M := IntermediateField.adjoin L ({y,z} : Set G)
    FiniteDimensional L M ∧ DerivationStable Differential.deriv M := by
  let M := IntermediateField.adjoin L ({y,z} : Set G)
  letI : FiniteDimensional L M := IntermediateField.finiteDimensional_adjoin_pair hy.isIntegral hz.isIntegral
  refine ⟨inferInstance,?_⟩
  letI : Differential M := differentialFiniteDimensional L M
  letI : DifferentialAlgebra L M := differentialAlgebraFiniteDimensional
  intro x hx
  let w : M := ⟨x,hx⟩
  have hw : M.val w′ = x′ :=
    algHom_deriv M.val M.val.injective w (Algebra.IsSeparable.isSeparable L w)
  rw [← hw]
  exact (Differential.deriv w).property

#print axioms finiteDifferentialPair
end Vienna08
