module
public import Vienna08.ParameterExchange
public import Vienna08.FiniteDifferentialAdjunction

@[expose] public section
open scoped RatFunc
namespace Vienna08

variable {F M G : Type*} [Field F] [Field M] [Field G] [Algebra F M] [Algebra F G]

/-- A relation algebraic over one transcendental ordinate reflects
along an actual embedding of the surrounding fields. -/
theorem isAlgebraic_adjoin_reflect_of_transcendental
    (j : M →ₐ[F] G) {x y : M} (hx : Transcendental F (j x))
    (hy : IsAlgebraic (Algebra.adjoin F ({j x} : Set G)) (j y)) :
    IsAlgebraic (Algebra.adjoin F ({x} : Set M)) y := by
  have ht : Transcendental F x := fun h => hx (h.algHom j)
  apply IntermediateField.isAlgebraic_adjoin_iff.mp
  apply isAlgebraic_adjoin_of_ratFunc ht
  apply (isAlgebraic_ratFunc_eval_map_iff j ht hx).mp
  exact isAlgebraic_ratFunc_of_adjoin hx (IntermediateField.isAlgebraic_adjoin_iff.mpr hy)

#print axioms isAlgebraic_adjoin_reflect_of_transcendental
end Vienna08
