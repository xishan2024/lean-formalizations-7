module
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section
open scoped TensorProduct
namespace Vienna08

/-- The tensor of a field extension with a generic rational function
field over the base is a domain. -/
theorem pureTranscendentalTensor_isDomain (F E S : Type*) [Field F] [Field E] [Algebra F E] :
    IsDomain (E ⊗[F] FractionRing (MvPolynomial S F)) := by
  let R := MvPolynomial S F
  let Q := FractionRing (MvPolynomial S F)
  let A := MvPolynomial S F ⊗[F] E
  let T := Q ⊗[R] A
  let e : (E ⊗[F] MvPolynomial S F) ≃ₐ[E] MvPolynomial S E := MvPolynomial.scalarRTensorAlgEquiv
  let a : A ≃+* MvPolynomial S E :=
    (Algebra.TensorProduct.comm F (MvPolynomial S F) E).toRingEquiv.trans e.toRingEquiv
  letI : IsDomain A := a.isDomain
  have hi : Function.Injective (algebraMap R A) :=
    Algebra.TensorProduct.includeLeft_injective (R:=F) (S:=R) (A:=R) (B:=E) (RingHom.injective (algebraMap F E))
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors R)
  have hm : M ≤ nonZeroDivisors A := map_le_nonZeroDivisors_of_injective (algebraMap R A) hi le_rfl
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  haveI : IsLocalization M T := IsLocalization.tensorRight (S:=A) Q (nonZeroDivisors R)
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hm
  let u : T ≃ₐ[R] (Q ⊗[F] E) := Algebra.TensorProduct.cancelBaseChange F R R Q E
  exact ((Algebra.TensorProduct.comm F E Q).toRingEquiv.trans u.toRingEquiv.symm).isDomain

#print axioms pureTranscendentalTensor_isDomain
end Vienna08
