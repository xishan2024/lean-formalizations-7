module
public import Vienna08.ClosedLiouvillianTower
public import Vienna08.MatrixRelationSpecialization
public import Vienna08.DifferentialTensorProduct
public import Vienna08.DifferentialFundamentalMatrixRatio
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
open Matrix
open scoped TensorProduct Differential
namespace Vienna08

variable {E : Type*} [Field E] [Algebra ℂ E]

/-- Restriction of a derivation to a stable field along a given inclusion. -/
theorem restrictDerivation_inclusion {D : Derivation ℤ E E}
    {F G : IntermediateField ℂ E} (h : F≤G) (hF : DerivationStable D F) (hG : DerivationStable D G)
    (x : F) :
    restrictFieldDerivation D G hG (IntermediateField.inclusion h x) =
      IntermediateField.inclusion h (restrictFieldDerivation D F hF x) := rfl

/-- A linear operation adjoins the entries of an invertible fundamental
matrix for a finite system over the preceding field, then takes the
algebraic closure (which need not be finite over the generated field). -/
structure ClosedPVEdge (D : Derivation ℤ E E) (F G : IntermediateField ℂ E) : Prop where
  generator : ∃ (L : IntermediateField ℂ E) (hFL : F≤L) (hLG : L≤G) (hL : DerivationStable D L),
    letI : Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
    letI : Algebra L G := (IntermediateField.inclusion hLG).toAlgebra
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (Y Yi : Matrix (Fin n) (Fin n) L),
      Y*Yi=1 ∧ Yi*Y=1 ∧
      differentialMatrix (restrictFieldDerivation D L hL) Y=A.map (algebraMap F L)*Y ∧
      IntermediateField.adjoin F (Set.range (fun k : Fin n × Fin n => Y k.1 k.2))=⊤ ∧
      ∀ x : G, IsAlgebraic L x

/-- An inverse Abelian-integral operation adjoins the base change of
a fixed one-variable complex function field, with the differential
equation of its rational tangent vector field, then takes algebraic closure. -/
structure ClosedFixedCurveEdge (D : Derivation ℤ E E) (F G : IntermediateField ℂ E) : Prop where
  generator : ∃ (L : IntermediateField ℂ E) (hFL : F≤L) (hLG : L≤G) (hL : DerivationStable D L),
    letI : Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
    letI : Algebra L G := (IntermediateField.inclusion hLG).toAlgebra
    ∃ (C : Type) (_ : Field C) (_ : Algebra ℂ C)
      (j : C →ₐ[ℂ] L) (t : C) (d : Derivation ℤ C C) (a : F),
      let k : F ⊗[ℂ] C →ₐ[ℂ] L := Algebra.TensorProduct.lift
        (IntermediateField.inclusion hFL) j (fun _ _ => Commute.all _ _)
      letI : Algebra (F ⊗[ℂ] C) L := k.toRingHom.toAlgebra
      IsFractionRing (F ⊗[ℂ] C) L ∧
      Transcendental ℂ t ∧ (∀ x : C, IsAlgebraic (Algebra.adjoin ℂ ({t} : Set C)) x) ∧
      d t≠0 ∧ (∀ c : ℂ,d (algebraMap ℂ C c)=0) ∧
      (∀ x : C, restrictFieldDerivation D L hL (j x)=algebraMap F L a*j (d x)) ∧
      ∀ x : G, IsAlgebraic L x

/-- Finite mixed expressions, with algebraic closure at every stage. -/
inductive ClosedMixedReach (D : Derivation ℤ E E) (F₀ : IntermediateField ℂ E) :
    IntermediateField ℂ E → Prop
  | base (stable : DerivationStable D F₀) (closed : IsAlgClosed F₀) : ClosedMixedReach D F₀ F₀
  | elementary {F G : IntermediateField ℂ E} (prev : ClosedMixedReach D F₀ F)
      (hFG : F≤G) (stable : DerivationStable D G) (closed : IsAlgClosed G)
      (edge : ClosedLiouvillianStep D F G hFG stable) : ClosedMixedReach D F₀ G
  | linear {F G : IntermediateField ℂ E} (prev : ClosedMixedReach D F₀ F)
      (hFG : F≤G) (stable : DerivationStable D G) (closed : IsAlgClosed G)
      (edge : ClosedPVEdge D F G) : ClosedMixedReach D F₀ G
  | fixedCurve {F G : IntermediateField ℂ E} (prev : ClosedMixedReach D F₀ F)
      (hFG : F≤G) (stable : DerivationStable D G) (closed : IsAlgClosed G)
      (edge : ClosedFixedCurveEdge D F G) : ClosedMixedReach D F₀ G

theorem ClosedMixedReach.stable {D : Derivation ℤ E E} {F G : IntermediateField ℂ E}
    (h : ClosedMixedReach D F G) : DerivationStable D G := by cases h <;> assumption

theorem ClosedMixedReach.closed {D : Derivation ℤ E E} {F G : IntermediateField ℂ E}
    (h : ClosedMixedReach D F G) : IsAlgClosed G := by cases h <;> assumption

theorem ClosedMixedReach.le {D : Derivation ℤ E E} {F G : IntermediateField ℂ E}
    (h : ClosedMixedReach D F G) : F≤G := by
  induction h with
  | base _ _ => exact le_rfl
  | elementary _ h _ _ _ ih | linear _ h _ _ _ ih | fixedCurve _ h _ _ _ ih => exact ih.trans h

#print axioms ClosedMixedReach.le
end Vienna08
