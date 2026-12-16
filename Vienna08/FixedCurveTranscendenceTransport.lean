module
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.Basic
public import Vienna08.FixedCurveConcreteBaseChange

@[expose] public section
open Polynomial
open scoped TensorProduct
namespace Vienna08

variable {K F C B : Type*} [Field K] [Field F] [Field C] [Field B]
  [Algebra K F] [Algebra K C] [Algebra F B] [Algebra (F ⊗[K] C) B]
  [IsScalarTower F (F ⊗[K] C) B] [IsFractionRing (F ⊗[K] C) B]

/-- The fixed curve's transcendental coordinate remains transcendental
after base change to the preceding coefficient field. -/
theorem fixedCurve_transcendental_transport {t : C} (ht : Transcendental K t) :
    Transcendental F (algebraMap (F ⊗[K] C) B (Algebra.TensorProduct.includeRight t)) := by
  let A := F ⊗[K] C
  let j := algebraMap A B
  let u : C →ₐ[K] A := Algebra.TensorProduct.includeRight
  let v : F →ₐ[F] A := Algebra.TensorProduct.includeLeft
  let b := Polynomial.basisMonomials K
  let bF := Polynomial.basisMonomials F
  let eq : F[X] ≃ₗ[F] (F ⊗[K] K[X]) := bF.repr.trans (b.baseChange F).repr.symm
  let e : K[X] →ₐ[K] C := Polynomial.aeval t
  have he : Function.Injective e := (transcendental_iff_injective.1 ht)
  let T : (F ⊗[K] K[X]) →ₐ[F] A := Algebra.TensorProduct.map (AlgHom.id F F) e
  have hT : Function.Injective T := by
    have hm : T.toLinearMap.restrictScalars K = e.toLinearMap.lTensor F := by
      apply TensorProduct.ext'
      intro x y
      rfl
    have hh := Module.Flat.lTensor_preserves_injective_linearMap (M:=F) e.toLinearMap he
    change Function.Injective (T.toLinearMap.restrictScalars K)
    rwa [hm]
  have hh : (Polynomial.aeval (u t)).toLinearMap = T.toLinearMap.comp eq.toLinearMap := by
    apply bF.ext
    intro n
    have hEq : eq (bF n) = (1:F) ⊗ₜ[K] b n := by
      change (b.baseChange F).repr.symm (bF.repr (bF n)) = _
      rw [Module.Basis.repr_self,Module.Basis.repr_symm_single,Module.Basis.baseChange_apply,one_smul]
    change Polynomial.aeval (u t) (bF n) = T (eq (bF n))
    rw [hEq]
    rw [show bF n = Polynomial.monomial n 1 from congrFun (Polynomial.coe_basisMonomials F) n,
      show b n = Polynomial.monomial n 1 from congrFun (Polynomial.coe_basisMonomials K) n,
      Polynomial.aeval_monomial,Algebra.TensorProduct.map_tmul]
    simp [e,u,Polynomial.aeval_monomial,← map_pow]
    rfl
  have hu : Function.Injective (Polynomial.aeval (R:=F) (u t)) := by
    change Function.Injective (Polynomial.aeval (u t)).toLinearMap
    rw [hh]
    exact hT.comp eq.injective
  apply transcendental_iff_injective.2
  have hc : (Polynomial.aeval (j (u t)) : F[X] →ₐ[F] B) =
      (IsScalarTower.toAlgHom F A B).comp (Polynomial.aeval (u t)) := by
    ext
    simp [j]
  rw [hc]
  exact (IsFractionRing.injective A B).comp hu

section Algebraicity
variable [Algebra K B] [IsScalarTower K F B] [IsScalarTower K (F ⊗[K] C) B]

/-- A one-variable fixed function field is still one-variable after
actual scalar extension, and passage to its fraction field. -/
theorem fixedCurve_relativeAlgebraicity_transport (t : C)
    (h : ∀ x : C, IsAlgebraic (Algebra.adjoin K ({t} : Set C)) x) :
    ∀ x : B, IsAlgebraic (Algebra.adjoin F
      ({algebraMap (F ⊗[K] C) B (Algebra.TensorProduct.includeRight t)} : Set B)) x := by
  let A := F ⊗[K] C
  let j := algebraMap A B
  let i : C →ₐ[K] B := (IsScalarTower.toAlgHom K A B).comp Algebra.TensorProduct.includeRight
  let T := Algebra.adjoin K ({t} : Set C)
  let P := Algebra.adjoin F ({i t} : Set B)
  let L := IntermediateField.adjoin F ({i t} : Set B)
  have hTP : T ≤ (P.restrictScalars K).comap i := by
    apply Algebra.adjoin_le
    rintro _ rfl
    exact Algebra.subset_adjoin (Set.mem_singleton _)
  let f : T →+* P :=
    { toFun := fun x => ⟨i x.val,hTP x.property⟩
      map_one' := Subtype.ext (map_one i)
      map_zero' := Subtype.ext (map_zero i)
      map_mul' := fun x y => Subtype.ext (map_mul i x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add i x.val y.val) }
  have hfi : Function.Injective f := fun x y e => Subtype.ext (i.injective (congrArg Subtype.val e))
  have hi (x : C) : IsAlgebraic L (i x) := by
    apply IntermediateField.isAlgebraic_adjoin_iff.mpr
    exact (h x).ringHom_of_comp_eq f i.toRingHom hfi rfl
  have hF (x : F) : IsAlgebraic L (algebraMap F B x) := by
    rw [IsScalarTower.algebraMap_apply F L B]
    exact isAlgebraic_algebraMap _
  have hA (x : A) : IsAlgebraic L (j x) := by
    induction x using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using (isAlgebraic_zero : IsAlgebraic L (0:B))
    | tmul a b =>
      have hh : j (a ⊗ₜ[K] b) = algebraMap F B a * i b := by
        rw [IsScalarTower.algebraMap_apply F A B]
        change j (a ⊗ₜ[K] b) = j (a ⊗ₜ[K] (1:C))*j ((1:F) ⊗ₜ[K] b)
        rw [← map_mul]
        change j (a ⊗ₜ[K] b) = j ((a ⊗ₜ[K] (1:C))*((1:F) ⊗ₜ[K] b))
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      rw [hh]
      exact (hF a).mul (hi b)
    | add a b ha hb =>
      rw [map_add]
      exact ha.add hb
  intro x
  apply IntermediateField.isAlgebraic_adjoin_iff.mp
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective A x
  rw [← he,div_eq_mul_inv]
  exact (hA a).mul (hA b).inv

end Algebraicity

#print axioms fixedCurve_transcendental_transport
#print axioms fixedCurve_relativeAlgebraicity_transport
end Vienna08
