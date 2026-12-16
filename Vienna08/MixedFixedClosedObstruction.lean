module
public import Vienna08.FixedCurveActualStage
public import Vienna08.FiniteDifferentialAdjunction
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
open scoped LaurentSeries TensorProduct Differential
namespace Vienna08

variable {F C B G S : Type*} [Field F] [Field C] [Field B] [Field G] [Field S]
  [CharZero F] [CharZero B] [IsAlgClosed F]
  [Algebra ℂ F] [Algebra ℂ C] [Algebra ℂ B] [Algebra ℂ G] [Algebra ℂ S]
  [Algebra F B] [Algebra F G] [Algebra F S] [Algebra B G] [Algebra C B] [Algebra C G]
  [Algebra (F ⊗[ℂ] C) B] [IsFractionRing (F ⊗[ℂ] C) B]
  [IsScalarTower F (F ⊗[ℂ] C) B] [IsScalarTower ℂ (F ⊗[ℂ] C) B]
  [IsScalarTower ℂ F B] [IsScalarTower ℂ F G] [IsScalarTower ℂ F S] [IsScalarTower ℂ C B]
  [IsScalarTower ℂ B G] [IsScalarTower F B G] [IsScalarTower C B G]
  [Differential B] [Differential G] [DifferentialAlgebra B G]

/-- Closing an inverse-integral stage algebraically does not add the
optimizer pair. Only the actual finite common field of the two
ordinates is needed in the trace/norm argument. -/
theorem fixedCurve_closedStage_no_logPair
    (t : C) (ht : Transcendental ℂ t)
    (hC : ∀ x : C, IsAlgebraic (Algebra.adjoin ℂ ({t} : Set C)) x)
    (hcB : ∀ c : C, algebraMap C B c = algebraMap (F ⊗[ℂ] C) B
      ((Algebra.TensorProduct.includeRight : C →ₐ[ℂ] F ⊗[ℂ] C) c))
    (d : Derivation ℤ C C) (hdt : d t≠0) (hdC : ∀ c : ℂ, d (algebraMap ℂ C c)=0)
    (a : F) (hDF : ∀ x : F, (algebraMap F B x)′ ∈ (algebraMap F B).range)
    (hDC : ∀ x : C, (algebraMap C B x)′=algebraMap F B a*algebraMap C B (d x))
    (hconst : ∀ x : G, x′=0 → x ∈ (algebraMap ℂ G).range)
    (j : S →ₐ[F] G) (e₁ e₂ : S →ₐ[F] F⸨X⸩) (y z : S) (hy0 : y≠0)
    (hyA : IsAlgebraic B (j y)) (hzA : IsAlgebraic B (j z))
    (hy₁ : 0≤(e₁ y).order) (hy₂ : 0≤(e₂ y).order)
    (hz₁ : (e₁ z).order<0) (hz₂ : (e₂ z).order<0)
    (hr : Transcendental ℂ ((e₁ y).coeff 0 / (e₂ y).coeff 0))
    (hlog : (j z)′=(j y)′/(j y)) : False := by
  let H := IntermediateField.adjoin B ({j y,j z} : Set G)
  obtain ⟨hfin,hstable⟩ := finiteDifferentialPair (j y) (j z) hyA hzA
  letI : FiniteDimensional B H := hfin
  letI : CharZero H := charZero_of_injective_algebraMap (algebraMap B H).injective
  let D := restrictFieldDerivation Differential.deriv H hstable
  letI : Differential H := ⟨D⟩
  letI : DifferentialAlgebra B H := ⟨fun x => by apply Subtype.ext; exact deriv_algebraMap x⟩
  letI : Algebra F H := ((algebraMap B H).comp (algebraMap F B)).toAlgebra
  letI : IsScalarTower F B H := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra C H := ((algebraMap B H).comp (algebraMap C B)).toAlgebra
  letI : IsScalarTower C B H := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra ℂ H := ((algebraMap B H).comp (algebraMap ℂ B)).toAlgebra
  letI : IsScalarTower ℂ B H := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower ℂ F H := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap B H (algebraMap ℂ B c) = algebraMap B H (algebraMap F B (algebraMap ℂ F c))
    rw [← IsScalarTower.algebraMap_apply ℂ F B]
  letI : IsScalarTower ℂ C H := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap B H (algebraMap ℂ B c) = algebraMap B H (algebraMap C B (algebraMap ℂ C c))
    rw [← IsScalarTower.algebraMap_apply ℂ C B]
  let yH : H := ⟨j y,IntermediateField.subset_adjoin B _ (Set.mem_insert _ _)⟩
  let zH : H := ⟨j z,IntermediateField.subset_adjoin B _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  let J : H →ₐ[F] G :=
    { __ := H.val.toRingHom
      commutes' := fun a => (IsScalarTower.algebraMap_apply F B G a).symm }
  have hlogH : D zH=D yH/yH := by
    apply J.injective
    rw [map_div₀]
    exact hlog
  have hcH (x : H) (hx : D x=0) : x ∈ (algebraMap ℂ H).range := by
    obtain ⟨k,hk⟩ := hconst x (congrArg Subtype.val hx)
    refine ⟨k,Subtype.ext ?_⟩
    change algebraMap B G (algebraMap ℂ B k) = (x : G)
    rwa [← IsScalarTower.algebraMap_apply ℂ B G]
  have hF (x : F) : D (algebraMap F H x) ∈ (algebraMap F H).range := by
    obtain ⟨b,hb⟩ := hDF x
    refine ⟨b,?_⟩
    change algebraMap B H (algebraMap F B b)= (algebraMap B H (algebraMap F B x))′
    rw [deriv_algebraMap,hb]
  have hDCH (x : C) : D (algebraMap C H x)=algebraMap F H a*algebraMap C H (d x) := by
    change (algebraMap B H (algebraMap C B x))′=
      algebraMap B H (algebraMap F B a)*algebraMap B H (algebraMap C B (d x))
    rw [deriv_algebraMap,hDC,map_mul]
  have hy0H : yH≠0 := by
    intro h
    apply hy0
    apply j.injective
    rw [map_zero]
    exact congrArg Subtype.val h
  obtain ⟨b,c,p,hc,hp,hrel⟩ := fixedCurve_actualStage_normalized_relation (K:=ℂ) (B:=B)
    t ht hC hcB d hdt hdC D a hF hDCH hcH hy0H hlogH
  let m := Module.finrank B H
  have hrelG : p.eval₂ (Polynomial.aeval (algebraMap F G c * (j y)^m)).toRingHom
      ((m:G)*j z+algebraMap F G b)=0 := by
    have hh := congrArg J.toRingHom hrel
    rw [Polynomial.hom_eval₂,map_zero] at hh
    have hJ (x : ℂ) : J (algebraMap ℂ H x)=algebraMap ℂ G x := by
      change algebraMap B G (algebraMap ℂ B x)=_
      exact (IsScalarTower.algebraMap_apply ℂ B G x).symm
    have hc' : J.toRingHom.comp
        (Polynomial.aeval (R:=ℂ) (algebraMap F H c*yH^m)).toRingHom =
        (Polynomial.aeval (R:=ℂ) (algebraMap F G c*(j y)^m)).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro r
        simpa using hJ r
      · have hX₁ : (Polynomial.aeval (R:=ℂ) (algebraMap F H c*yH^m)).toRingHom Polynomial.X =
            algebraMap F H c*yH^m := Polynomial.aeval_X _
        have hX₂ : (Polynomial.aeval (R:=ℂ) (algebraMap F G c*(j y)^m)).toRingHom Polynomial.X =
            algebraMap F G c*(j y)^m := Polynomial.aeval_X _
        rw [RingHom.comp_apply,hX₁,hX₂]
        change J (algebraMap F H c*yH^m)=algebraMap F G c*(j y)^m
        rw [map_mul,map_pow,J.commutes]
        rfl
    have hz' : J.toRingHom ((m:H)*zH+algebraMap F H b)=(m:G)*j z+algebraMap F G b := by
      have h : J zH=j z := rfl
      change J ((m:H)*zH+algebraMap F H b) = _
      rw [map_add,map_mul,map_natCast,h,J.commutes]
    change p.eval₂ (J.toRingHom.comp (Polynomial.aeval (R:=ℂ)
      (algebraMap F H c*yH^m)).toRingHom) (J.toRingHom ((m:H)*zH+algebraMap F H b))=0 at hh
    rwa [hc',hz'] at hh
  exact fixedCurve_normalized_twoPole_pullback j e₁ e₂ y z hy₁ hy₂ hz₁ hz₂ hr
    m Module.finrank_pos b c hc p hp hrelG

#print axioms fixedCurve_closedStage_no_logPair
end Vienna08
