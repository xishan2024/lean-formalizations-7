module
public import Vienna08.GeneratedCoordinateAutomorphism
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
namespace Vienna08
variable {F A L : Type*} [Field F] [CommRing A] [IsDomain A] [Field L]
  [Algebra F A] [Algebra F L] [Algebra A L] [IsScalarTower F A L] [IsFractionRing A L]

/-- An automorphism of a finite-type coordinate algebra extends to its
actual fraction field with its original action on every generator. -/
theorem fractionCoordinateAutomorphism_extends (a : A ≃ₐ[F] A) :
    ∃ e : L ≃ₐ[F] L, ∀ x : A, e (algebraMap A L x) = algebraMap A L (a x) := by
  let j := algebraMap A L
  let f : L →+* L := IsFractionRing.lift (g:=j.comp a.toRingHom) ((IsFractionRing.injective A L).comp a.injective)
  let g : L →+* L := IsFractionRing.lift (g:=j.comp a.symm.toRingHom) ((IsFractionRing.injective A L).comp a.symm.injective)
  have hf (x : A) : f (j x) = j (a x) := IsFractionRing.lift_algebraMap _ _
  have hg (x : A) : g (j x) = j (a.symm x) := IsFractionRing.lift_algebraMap _ _
  have hfg : f.comp g = RingHom.id L := by
    apply IsFractionRing.ringHom_ext (A:=A)
    intro x
    change f (g (j x))=j x
    rw [hg,hf,a.apply_symm_apply]
  have hgf : g.comp f = RingHom.id L := by
    apply IsFractionRing.ringHom_ext (A:=A)
    intro x
    change g (f (j x))=j x
    rw [hf,hg,a.symm_apply_apply]
  let u : L ≃+* L :=
    { f with
      invFun := g
      left_inv := RingHom.congr_fun hgf
      right_inv := RingHom.congr_fun hfg }
  let e : L ≃ₐ[F] L := AlgEquiv.ofRingEquiv (f:=u) (fun c => by
    change f (algebraMap F L c) = _
    rw [IsScalarTower.algebraMap_apply F A L,hf,a.commutes])
  exact ⟨e,hf⟩


open scoped IntermediateField.algebraAdjoinAdjoin

/-- An invertible change of generating tuple preserving the relations acts
on the exact generated fraction field. -/
theorem generatedFractionAutomorphism_of_tuple_relation {K E I : Type*}
    [Field K] [Field E] [Algebra K E] [Finite I] (x y : I → E)
    (hgen : Algebra.adjoin K (Set.range x) = Algebra.adjoin K (Set.range y))
    (hrel : ∀ p : MvPolynomial I K, MvPolynomial.aeval x p=0 → MvPolynomial.aeval y p=0) :
    let L := IntermediateField.adjoin K (Set.range x)
    ∃ e : L ≃ₐ[K] L, ∀ i,
      (e ⟨x i,IntermediateField.subset_adjoin K _ ⟨i,rfl⟩⟩).val = y i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  obtain ⟨a,ha⟩ := generatedCoordinateAutomorphism_of_tuple_relation x y hgen hrel
  obtain ⟨e,he⟩ := fractionCoordinateAutomorphism_extends (F:=K) (A:=A) (L:=L) a
  refine ⟨e,fun i => ?_⟩
  let X : A := ⟨x i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  change (e (algebraMap A L X)).val = y i
  rw [he]
  exact ha i

#print axioms fractionCoordinateAutomorphism_extends
#print axioms generatedFractionAutomorphism_of_tuple_relation
end Vienna08
