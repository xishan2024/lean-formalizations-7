module
public import Vienna08.ClosedMixedDifferentialTower
public import Vienna08.MixedPVClosedObstruction
public import Vienna08.MixedFixedClosedObstruction

@[expose] public section
open HahnSeries
open scoped LaurentSeries TensorProduct Differential
namespace Vienna08

variable {E : Type*} [Field E] [Algebra ℂ E]

theorem ClosedPVEdge.excludes_logPair
    {D : Derivation ℤ E E} {F G : IntermediateField ℂ E}
    (h : ClosedPVEdge D F G) (hFG : F≤G) (hF : DerivationStable D F) (hG : DerivationStable D G)
    [IsAlgClosed F]
    (hconst : ∀ x : E,D x=0 → x ∈ (algebraMap ℂ E).range)
    (hc₀ : ∀ c : ℂ,D (algebraMap ℂ E c)=0) :
    letI : Algebra F G := (IntermediateField.inclusion hFG).toAlgebra
    ∀ (y z : G), Transcendental F y → Transcendental F z → y≠0 →
      IsAlgebraic (Algebra.adjoin F ({y} : Set G)) z →
      IsAlgebraic (Algebra.adjoin F ({z} : Set G)) y →
      restrictFieldDerivation D G hG z =
        restrictFieldDerivation D G hG y/y → False := by
  obtain ⟨L,hFL,hLG,hL,n,A,Y,Yi,hY,hYi,hmat,hgen,hAlg⟩ := h.generator
  letI : Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
  letI : Algebra L G := (IntermediateField.inclusion hLG).toAlgebra
  letI : Algebra F G := (IntermediateField.inclusion hFG).toAlgebra
  letI : IsScalarTower F L G := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower ℂ F L := IsScalarTower.of_algebraMap_eq' rfl
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  letI : Differential F := ⟨restrictFieldDerivation D F hF⟩
  letI : Differential L := ⟨restrictFieldDerivation D L hL⟩
  letI : Differential G := ⟨restrictFieldDerivation D G hG⟩
  letI : DifferentialAlgebra F L := ⟨fun _ => rfl⟩
  letI : DifferentialAlgebra L G := ⟨fun _ => rfl⟩
  letI : Algebra ℂ (L ⊗[F] L) :=
    ((Algebra.TensorProduct.includeLeft : L →ₐ[F] L ⊗[F] L).toRingHom.comp (algebraMap ℂ L)).toAlgebra
  have hcL (x : L) (hx : x′=0) : x ∈ (algebraMap ℂ L).range := by
    obtain ⟨c,hc⟩ := hconst (x:E) (congrArg Subtype.val hx)
    exact ⟨c,Subtype.ext hc⟩
  have hFType : Algebra.EssFiniteType F L := by
    apply IntermediateField.fg_top_iff.mp
    rw [← hgen]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range (fun k : Fin n × Fin n => Y k.1 k.2))
  letI : Algebra.EssFiniteType F L := hFType
  intro y z hy hz hy0 hzY hyZ hlog
  exact PV_closedStage_no_logPair A Y Yi hY hYi hmat hgen hcL
    (fun c => Subtype.ext (hc₀ c)) rfl (hAlg y) (hAlg z) hy hz hy0 hzY hyZ hlog

theorem ClosedFixedCurveEdge.excludes_logPair_at_two_poles
    {D : Derivation ℤ E E} {F G : IntermediateField ℂ E}
    (h : ClosedFixedCurveEdge D F G) (hFG : F≤G) (hF : DerivationStable D F) (hG : DerivationStable D G)
    [IsAlgClosed F]
    (hconst : ∀ x : E,D x=0 → x ∈ (algebraMap ℂ E).range) :
    letI : Algebra F G := (IntermediateField.inclusion hFG).toAlgebra
    ∀ {S : Type*} [Field S] [Algebra F S] [Algebra ℂ S] [IsScalarTower ℂ F S],
      ∀ (j : S →ₐ[F] G) (p₁ p₂ : S →ₐ[F] F⸨X⸩) (y z : S), y≠0 →
      0≤(p₁ y).order → 0≤(p₂ y).order → (p₁ z).order<0 → (p₂ z).order<0 →
      Transcendental ℂ ((p₁ y).coeff 0 / (p₂ y).coeff 0) →
      restrictFieldDerivation D G hG (j z) =
        restrictFieldDerivation D G hG (j y)/(j y) → False := by
  obtain ⟨L,hFL,hLG,hL,C,instC,instCAlg,ι,t,d,a,hFrac,ht,hC,hdt,hdC,hDC,hAlg⟩ := h.generator
  letI : Field C := instC
  letI : Algebra ℂ C := instCAlg
  letI : Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
  letI : Algebra L G := (IntermediateField.inclusion hLG).toAlgebra
  letI : Algebra F G := (IntermediateField.inclusion hFG).toAlgebra
  letI : IsScalarTower F L G := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower ℂ F L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower ℂ F G := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower ℂ L G := IsScalarTower.of_algebraMap_eq' rfl
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  letI : Differential L := ⟨restrictFieldDerivation D L hL⟩
  letI : Differential G := ⟨restrictFieldDerivation D G hG⟩
  letI : DifferentialAlgebra L G := ⟨fun _ => rfl⟩
  let k : F ⊗[ℂ] C →ₐ[ℂ] L := Algebra.TensorProduct.lift
    (IntermediateField.inclusion hFL) ι (fun _ _ => Commute.all _ _)
  letI : Algebra (F ⊗[ℂ] C) L := k.toRingHom.toAlgebra
  letI : IsFractionRing (F ⊗[ℂ] C) L := hFrac
  letI : IsScalarTower F (F ⊗[ℂ] C) L := IsScalarTower.of_algebraMap_eq (R:=F) (S:=F ⊗[ℂ] C) (A:=L) fun x => by
    change _ = k (x ⊗ₜ[ℂ] (1:C))
    rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    rfl
  letI : IsScalarTower ℂ (F ⊗[ℂ] C) L := IsScalarTower.of_algebraMap_eq (R:=ℂ) (S:=F ⊗[ℂ] C) (A:=L) fun x => (k.commutes x).symm
  letI : Algebra C L := ι.toRingHom.toAlgebra
  letI : Algebra C G := ((algebraMap L G).comp (algebraMap C L)).toAlgebra
  letI : IsScalarTower C L G := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower ℂ C L := IsScalarTower.of_algebraMap_eq (R:=ℂ) (S:=C) (A:=L) fun x => (ι.commutes x).symm
  have hi (x : C) : ι x = k ((1:F) ⊗ₜ[ℂ] x) := by
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  have hf (x : F) : (algebraMap F L x)′ ∈ (algebraMap F L).range :=
    ⟨⟨D (x:E),hF _ x.property⟩,rfl⟩
  have hcG (x : G) (hx : x′=0) : x ∈ (algebraMap ℂ G).range := by
    obtain ⟨c,hc⟩ := hconst (x:E) (congrArg Subtype.val hx)
    exact ⟨c,Subtype.ext hc⟩
  intro S _ _ _ _ j p₁ p₂ y z hy hy₁ hy₂ hz₁ hz₂ hratio hlog
  exact fixedCurve_closedStage_no_logPair t ht hC hi d hdt hdC a hf hDC hcG
    j p₁ p₂ y z hy (hAlg (j y)) (hAlg (j z)) hy₁ hy₂ hz₁ hz₂ hratio hlog

#print axioms ClosedPVEdge.excludes_logPair
#print axioms ClosedFixedCurveEdge.excludes_logPair_at_two_poles
end Vienna08
