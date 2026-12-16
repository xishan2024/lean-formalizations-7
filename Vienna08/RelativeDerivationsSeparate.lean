module
public import Vienna08.ConstantFieldFixedAutomorphisms

@[expose] public section

open Set

namespace Vienna08
set_option maxHeartbeats 1400000

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]

/-- A relative derivation differentiating a prescribed transcendental
element can be constructed even when the extension has many other
independent parameters. -/
theorem exists_relative_derivation_at_transcendental {x : E} (hx : Transcendental F x) :
    ∃ V : Derivation ℤ E E, V x = 1 ∧ ∀ a : F, V (algebraMap F E a)=0 := by
  classical
  have hsin : AlgebraicIndepOn F (id : E → E) ({x} : Set E) := by
    change AlgebraicIndependent F ((↑) : ({x} : Set E) → E)
    rw [algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set E))]
    exact hx
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset hsin
  let p : s := ⟨x,hsub (mem_singleton _)⟩
  let M : Set s := {i | i≠p}
  let S : Set E := ((↑) : s → E) '' M
  let L : IntermediateField F E := IntermediateField.adjoin F S
  have hL : Transcendental L x := by
    have hp : p ∉ M := by simp [M]
    have h := hs.1.transcendental_adjoin hp
    exact fun he => h (IntermediateField.isAlgebraic_adjoin_iff.mp he)
  let B := Algebra.adjoin L ({x} : Set E)
  have hsub' : Algebra.adjoin F (Set.range ((↑) : s → E)) ≤ B.restrictScalars F := by
    apply Algebra.adjoin_le
    rintro a ⟨i,rfl⟩
    change (i:E) ∈ B
    by_cases hi : i = p
    · rw [hi]
      exact Algebra.subset_adjoin (Set.mem_singleton _)
    · let α : L := ⟨i,IntermediateField.subset_adjoin F S ⟨i,hi,rfl⟩⟩
      exact B.algebraMap_mem α
  have hA (w : E) : IsAlgebraic (Algebra.adjoin L ({x} : Set E)) w := by
    have hh := hs.isAlgebraic.isAlgebraic w
    exact hh.tower_top_of_subalgebra_le hsub'
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  obtain ⟨V,hV,hc⟩ := exists_vertical_rational_derivation hL hA
  refine ⟨V,hV,fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply F L E]
  exact hc _

theorem algebraic_of_all_relative_derivations_vanish {x : E}
    (h : ∀ V : Derivation ℤ E E, (∀ a : F, V (algebraMap F E a)=0) → V x=0) :
    IsAlgebraic F x := by
  by_contra hx
  obtain ⟨V,hV,hc⟩ := exists_relative_derivation_at_transcendental
    (show Transcendental F x from hx)
  exact one_ne_zero (hV.symm.trans (h V hc))

/-- A spanning family of relative infinitesimals suffices to detect constants;
the matrix-group step must still provide such a family. -/
theorem algebraic_of_relative_derivation_generators_vanish {S : Set (Derivation ℤ E E)} {x : E}
    (hSpan : ∀ V : Derivation ℤ E E, (∀ a : F, V (algebraMap F E a)=0) →
      V ∈ Submodule.span E S)
    (hx : ∀ V ∈ S, V x=0) :
    IsAlgebraic F x := by
  apply algebraic_of_all_relative_derivations_vanish
  intro V hV
  have h := hSpan V hV
  clear hV
  induction h using Submodule.span_induction with
  | mem W hW => exact hx W hW
  | zero => rfl
  | add W₁ W₂ _ _ h₁ h₂ => simp [Derivation.add_apply,h₁,h₂]
  | smul a W _ hW => simp [Derivation.smul_apply,hW]

end Vienna08
