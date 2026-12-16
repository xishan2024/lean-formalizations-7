module
public import Vienna08.PureTranscendentalTensorDomain
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.Algebra.Field.ULift

@[expose] public section
open scoped TensorProduct
namespace Vienna08

/-- A base algebra injecting into a field does not introduce nilpotents
when tensored with a finite-type separable field extension. -/
theorem separableFieldTensor_injectiveBase_isReduced (K B C E : Type*)
    [Field K] [CommRing B] [Field C] [Field E] [Algebra K B] [Algebra K E] [Algebra K C]
    [Algebra.IsSeparable K E] [Algebra.EssFiniteType K E]
    (j : B →ₐ[K] C) (hj : Function.Injective j) : IsReduced (B ⊗[K] E) := by
  letI : Algebra.FormallyUnramified K E := Algebra.FormallyUnramified.of_isSeparable K E
  letI : IsReduced (C ⊗[K] E) := Algebra.FormallyUnramified.isReduced_of_field C (C ⊗[K] E)
  let g : (B ⊗[K] E) →ₐ[K] (C ⊗[K] E) := Algebra.TensorProduct.map j (AlgHom.id K E)
  have hgm : g.toLinearMap = j.toLinearMap.rTensor E := by
    apply TensorProduct.ext'
    intro a x
    rfl
  have hg : Function.Injective g := by
    change Function.Injective g.toLinearMap
    rw [hgm]
    exact Module.Flat.rTensor_preserves_injective_linearMap (M:=E) j.toLinearMap hj
  exact isReduced_of_injective g.toRingHom hg

theorem separableFieldTensor_domainBase_isReduced (K B E : Type*)
    [Field K] [CommRing B] [IsDomain B] [Field E] [Algebra K B] [Algebra K E]
    [Algebra.IsSeparable K E] [Algebra.EssFiniteType K E] : IsReduced (B ⊗[K] E) := by
  let C := ULift.{0} (FractionRing B)
  let up : FractionRing B ≃+* C := ULift.ringEquiv.symm
  let bC : B →+* C := up.toRingHom.comp (algebraMap B (FractionRing B))
  let αC : Algebra K C := (bC.comp (algebraMap K B)).toAlgebra
  letI : Algebra K C := αC
  let j : B →ₐ[K] C := { bC with commutes' := fun k => rfl }
  have hj : Function.Injective j := up.injective.comp (IsFractionRing.injective B (FractionRing B))
  exact separableFieldTensor_injectiveBase_isReduced K B C E j hj

theorem separableTensor_cancelBaseChange (F K L E : Type*)
    [Field F] [Field K] [Field E] [Field L] [Algebra F K] [Algebra F E] [Algebra F L]
    [Algebra K E] [IsScalarTower F K E] [Algebra.IsSeparable K E] [Algebra.EssFiniteType K E]
    (hD : IsDomain (K ⊗[F] L)) : IsReduced (E ⊗[F] L) := by
  letI : IsDomain (K ⊗[F] L) := hD
  letI : IsReduced ((K ⊗[F] L) ⊗[K] E) := separableFieldTensor_domainBase_isReduced K (K ⊗[F] L) E
  let a : (E ⊗[K] (K ⊗[F] L)) ≃ₐ[K] (E ⊗[F] L) :=
    Algebra.TensorProduct.cancelBaseChange F K K E L
  let b : (E ⊗[K] (K ⊗[F] L)) ≃ₐ[K] ((K ⊗[F] L) ⊗[K] E) :=
    Algebra.TensorProduct.comm K E (K ⊗[F] L)
  exact isReduced_of_injective (b.toRingHom.comp a.symm.toRingHom)
    (b.injective.comp a.symm.injective)

set_option backward.isDefEq.respectTransparency false in
/-- A finitely generated separable extension of a field above a rational
transcendence basis remains reduced after all field base changes. -/
theorem separablyGeneratedFieldTensor_isReduced (F L E : Type*)
    [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    [Algebra.EssFiniteType F E] [Algebra.IsSeparablyGenerated F E] :
    IsReduced (E ⊗[F] L) := by
  obtain ⟨s, hs, hsep⟩ := (show Algebra.IsSeparablyGenerated F E from inferInstance).isSeparable
  let K := IntermediateField.adjoin F s
  have hrange : Set.range ((↑) : s → E) = s := Subtype.range_coe
  let e' := hs.1.aevalEquivField
  let e : FractionRing (MvPolynomial s F) ≃ₐ[F] K :=
    e'.trans (IntermediateField.equivOfEq (congrArg (IntermediateField.adjoin F) hrange))
  let B := K ⊗[F] L
  have hD : IsDomain (L ⊗[F] FractionRing (MvPolynomial s F)) := pureTranscendentalTensor_isDomain F L s
  let eB : B ≃ₐ[F] (L ⊗[F] FractionRing (MvPolynomial s F)) :=
    (Algebra.TensorProduct.comm F K L).trans (Algebra.TensorProduct.congr (AlgEquiv.refl) e.symm)
  letI : IsDomain B := eB.injective.isDomain eB.toRingHom
  letI : Algebra.IsSeparable K E := hsep
  letI : Algebra.EssFiniteType K E := Algebra.EssFiniteType.of_comp F K E
  exact separableTensor_cancelBaseChange F K L E ‹IsDomain B›

#print axioms separablyGeneratedFieldTensor_isReduced
end Vienna08
