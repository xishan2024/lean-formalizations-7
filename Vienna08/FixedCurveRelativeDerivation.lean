module
public import Vienna08.RelativeDerivationsSeparate
public import Vienna08.SeparableOrbitDifferential
public import Vienna08.LiouvillianFirstStage

@[expose] public section
open Polynomial
namespace Vienna08

variable {K L M : Type*} [Field K] [Field L] [Field M] [CharZero K] [Algebra K L]
  [Algebra L M] [Algebra K M] [IsScalarTower K L M]

/-- A derivation along a field inclusion is determined by the coefficient
field and a transcendence generator, even when its values lie outside
the source field. -/
theorem derivation_along_trdegOne_ext (D d : Derivation ℤ L M) (t : L)
    (hA : ∀ w : L, IsAlgebraic (Algebra.adjoin K ({t} : Set L)) w)
    (hK : ∀ x : K,D (algebraMap K L x)=d (algebraMap K L x))
    (ht : D t=d t) : D=d := by
  let V := D-d
  let T : IntermediateField K L :=
    { carrier := {x | V x=0}
      zero_mem' := by change V 0 = 0; simp
      one_mem' := by change V 1 = 0; simp
      add_mem' := by
        intro a b ha hb
        change V a=0 at ha
        change V b=0 at hb
        change V (a+b)=0
        rw [map_add,ha,hb,zero_add]
      mul_mem' := by
        intro a b ha hb
        change V a=0 at ha
        change V b=0 at hb
        change V (a*b)=0
        rw [V.leibniz,ha,hb,smul_zero,smul_zero,zero_add]
      inv_mem' := by
        intro a ha
        change V a=0 at ha
        change V a⁻¹=0
        rw [V.leibniz_inv,ha,smul_zero]
      algebraMap_mem' := by intro a; exact sub_eq_zero.mpr (hK a) }
  let F := IntermediateField.adjoin K ({t} : Set L)
  have hFT : F ≤ T := IntermediateField.adjoin_le_iff.mpr (fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact sub_eq_zero.mpr ht)
  have hzero (x : F) : V (algebraMap F L x)=0 := hFT x.property
  have hall (x : L) : V x=0 := by
    letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have hx : IsAlgebraic F x := IntermediateField.isAlgebraic_adjoin_iff.mpr (hA x)
    let p := minpoly F x
    have hp : Polynomial.aeval x p=0 := minpoly.aeval F x
    have hn : Polynomial.aeval x p.derivative≠0 :=
      (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero hp
    have he := Derivation.apply_aeval_eq' (0 : Derivation ℤ F M) V (LinearMap.id : M →ₗ[F] M)
      (fun a => (hzero a).symm) x p
    rw [hp,map_zero] at he
    have hh : (0 : Derivation ℤ F M).mapCoeffs p = 0 := by
      ext n
      rfl
    rw [hh,map_zero,map_zero,zero_add] at he
    exact (smul_eq_zero.mp he.symm).resolve_left hn
  ext x
  exact sub_eq_zero.mp (hall x)

section Curve
variable {F C E : Type*} [Field F] [Field C] [Field E] [CharZero F] [CharZero E]
  [Algebra K F] [Algebra K C] [Algebra K E] [Algebra F E] [Algebra C E]
  [IsScalarTower K F E] [IsScalarTower K C E]

/-- Lift the relative vector field of the fixed curve to the common field.
It kills the earlier coefficient field and is not an extra axiom. -/
theorem fixedCurve_relativeDerivation_lift (d : Derivation ℤ C C) (t : C)
    (hA : ∀ x : C, IsAlgebraic (Algebra.adjoin K ({t} : Set C)) x)
    (hconst : ∀ a : K,d (algebraMap K C a)=0)
    (ht : Transcendental F (algebraMap C E t)) :
    ∃ δ : Derivation ℤ E E, (∀ a : F,δ (algebraMap F E a)=0) ∧
      ∀ b : C,δ (algebraMap C E b)=algebraMap C E (d b) := by
  obtain ⟨V,hV,hVF⟩ := exists_relative_derivation_at_transcendental ht
  let δ := algebraMap C E (d t) • V
  have hF (a : F) : δ (algebraMap F E a)=0 := by
    change algebraMap C E (d t) * V (algebraMap F E a)=0
    rw [hVF,mul_zero]
  refine ⟨δ,hF,?_⟩
  let D₁ : Derivation ℤ C E := δ.compAlgebraMap C
  let D₂ : Derivation ℤ C E := (Algebra.linearMap C E).compDer d
  have hEq : D₁=D₂ := by
    apply derivation_along_trdegOne_ext (K:=K) D₁ D₂ t hA
    · intro a
      change δ (algebraMap C E (algebraMap K C a))=algebraMap C E (d (algebraMap K C a))
      rw [hconst,map_zero,← IsScalarTower.algebraMap_apply K C E,IsScalarTower.algebraMap_apply K F E,hF]
    · change algebraMap C E (d t)*V (algebraMap C E t)=algebraMap C E (d t)
      rw [hV,mul_one]
  exact DFunLike.congr_fun hEq

/-- The inverse-integral differential equation implies commutation of
the absolute and the relative derivations in the full composed field. -/
theorem fixedCurve_derivations_commute_of_inverse
    (D δ : Derivation ℤ E E) (d : Derivation ℤ C C) (t : C) (a : F)
    (ht : Transcendental F (algebraMap C E t))
    (hA : ∀ x : E, IsAlgebraic (Algebra.adjoin F ({algebraMap C E t} : Set E)) x)
    (hDF : ∀ b : F, D (algebraMap F E b) ∈ (algebraMap F E).range)
    (hδF : ∀ b : F,δ (algebraMap F E b)=0)
    (hδC : ∀ b : C,δ (algebraMap C E b)=algebraMap C E (d b))
    (hDC : ∀ b : C,D (algebraMap C E b)=algebraMap F E a*algebraMap C E (d b)) :
    Function.Commute D δ := by
  apply derivations_commute_of_rational_generator D δ ht hA
  · intro b
    obtain ⟨f,hf⟩ := hDF b
    rw [hδF,map_zero,← hf,hδF]
  · rw [hδC,hDC,hDC,δ.leibniz,smul_eq_mul,smul_eq_mul,hδF,mul_zero,add_zero,hδC]

end Curve

#print axioms derivation_along_trdegOne_ext
#print axioms fixedCurve_relativeDerivation_lift
#print axioms fixedCurve_derivations_commute_of_inverse
end Vienna08
