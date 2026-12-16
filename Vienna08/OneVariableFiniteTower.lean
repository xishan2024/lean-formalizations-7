module
public import Vienna08.FixedCurveTranscendenceTransport
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section
open Polynomial
namespace Vienna08

variable {F B E : Type*} [Field F] [Field B] [Field E]
  [Algebra F B] [Algebra B E] [Algebra F E] [IsScalarTower F B E]
  [FiniteDimensional B E]

/-- A finite common cover of a one-variable field is still algebraic
over its original parameter after the actual coefficient inclusion. -/
theorem oneVariable_finiteTower_algebraic (t : B)
    (hB : ∀ b : B, IsAlgebraic (Algebra.adjoin F ({t} : Set B)) b) :
    ∀ x : E, IsAlgebraic (Algebra.adjoin F ({algebraMap B E t} : Set E)) x := by
  let i := IsScalarTower.toAlgHom F B E
  let T := IntermediateField.adjoin F ({t} : Set B)
  let U := IntermediateField.adjoin F ({i t} : Set E)
  have hU : T.map i = U := by
    rw [show T = IntermediateField.adjoin F ({t} : Set B) from rfl,IntermediateField.adjoin_map]
    simp [U]
  let e : T ≃ₐ[F] U := (T.equivMap i).trans (IntermediateField.equivOfEq hU)
  have hi (b : B) : IsAlgebraic U (i b) := by
    have hh : IsAlgebraic T b := IntermediateField.isAlgebraic_adjoin_iff.mpr (hB b)
    exact hh.ringHom_of_comp_eq e.toRingHom i.toRingHom e.injective rfl
  let G := algebraicClosure U E
  intro x
  let p := (minpoly B x).map i.toRingHom
  have hp : p.Monic := (minpoly.monic (IsAlgebraic.of_finite B x).isIntegral).map _
  have hl : p ∈ Polynomial.lifts (algebraMap G E) := by
    apply (Polynomial.lifts_iff_coeff_lifts p).mpr
    intro n
    rw [show p = (minpoly B x).map i.toRingHom from rfl,Polynomial.coeff_map]
    exact ⟨⟨_,mem_algebraicClosure_iff.mpr (hi _)⟩,rfl⟩
  obtain ⟨q,hq⟩ := hl
  change q.map (algebraMap G E) = p at hq
  have hqA : IsAlgebraic G x := by
    refine ⟨q,?_ ,?_⟩
    · intro h0
      rw [h0,Polynomial.map_zero] at hq
      exact hp.ne_zero hq.symm
    · have hroot := minpoly.aeval B x
      have he : p.eval₂ (RingHom.id E) x=0 := by
        rw [show p = (minpoly B x).map i.toRingHom from rfl,Polynomial.eval₂_map,RingHom.id_comp]
        exact hroot
      rw [← hq,Polynomial.eval₂_map,RingHom.id_comp] at he
      exact he
  exact IntermediateField.isAlgebraic_adjoin_iff.mp (hqA.restrictScalars U)

#print axioms oneVariable_finiteTower_algebraic
end Vienna08
