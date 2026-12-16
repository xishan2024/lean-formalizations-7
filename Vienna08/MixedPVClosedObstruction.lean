module
public import Vienna08.PVFiniteExtensionObstruction
public import Vienna08.MixedFinitePairReflection

@[expose] public section
open Matrix
open scoped TensorProduct Differential
namespace Vienna08

variable {F L G I : Type*} [Field F] [Field L] [Field G] [CharZero F] [CharZero L]
  [IsAlgClosed F] [Algebra ℂ F] [Algebra F L] [Algebra ℂ L] [IsScalarTower ℂ F L]
  [Algebra F G] [Algebra L G] [IsScalarTower F L G] [Algebra ℂ (L ⊗[F] L)]
  [Fintype I] [DecidableEq I] [Differential F] [Differential L] [Differential G]
  [DifferentialAlgebra F L] [DifferentialAlgebra L G] [Algebra.EssFiniteType F L]

/-- The closed linear stage is excluded even when the surrounding
algebraic closure is infinite: the two ordinates generate a finite
actual differential subfield. -/
theorem PV_closedStage_no_logPair (A : Matrix I I F) (Y Yi : Matrix I I L)
    (hL : Y*Yi=1) (hR : Yi*Y=1)
    (hY : differentialMatrix Differential.deriv Y=A.map (algebraMap F L)*Y)
    (hgen : IntermediateField.adjoin F (Set.range fun k : I×I => Y k.1 k.2)=⊤)
    (hc : ∀ x : L, x′=0 → x ∈ (algebraMap ℂ L).range)
    (hc₀ : ∀ c : ℂ, (algebraMap ℂ L c)′=0)
    (hK : algebraMap ℂ (L ⊗[F] L) =
      (Algebra.TensorProduct.includeLeft : L →ₐ[F] L ⊗[F] L).toRingHom.comp (algebraMap ℂ L))
    {y z : G} (hya : IsAlgebraic L y) (hza : IsAlgebraic L z)
    (hyt : Transcendental F y) (hzt : Transcendental F z) (hy0 : y≠0)
    (hzY : IsAlgebraic (Algebra.adjoin F ({y} : Set G)) z)
    (hyZ : IsAlgebraic (Algebra.adjoin F ({z} : Set G)) y)
    (hlog : z′=y′/y) : False := by
  let H := IntermediateField.adjoin L ({y,z} : Set G)
  obtain ⟨hfin,hstable⟩ := finiteDifferentialPair y z hya hza
  letI : FiniteDimensional L H := hfin
  letI : CharZero H := charZero_of_injective_algebraMap (algebraMap L H).injective
  letI : Differential H := ⟨restrictFieldDerivation Differential.deriv H hstable⟩
  letI : DifferentialAlgebra L H := ⟨fun x => by
    apply Subtype.ext
    exact deriv_algebraMap x⟩
  letI : Algebra F H := ((algebraMap L H).comp (algebraMap F L)).toAlgebra
  letI : IsScalarTower F L H := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra ℂ H := ((algebraMap L H).comp (algebraMap ℂ L)).toAlgebra
  letI : IsScalarTower ℂ L H := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower ℂ F H := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L H (algebraMap ℂ L c) = algebraMap L H (algebraMap F L (algebraMap ℂ F c))
    rw [← IsScalarTower.algebraMap_apply ℂ F L]
  let yH : H := ⟨y,IntermediateField.subset_adjoin L _ (Set.mem_insert _ _)⟩
  let zH : H := ⟨z,IntermediateField.subset_adjoin L _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  let j : H →ₐ[F] G :=
    { __ := H.val.toRingHom
      commutes' := fun a => (IsScalarTower.algebraMap_apply F L G a).symm }
  have hlogH : zH′=yH′/yH := by
    apply j.injective
    rw [map_div₀]
    exact hlog
  have hcy (x : H) (h0 : x′=0) : x ∈ (algebraMap ℂ H).range :=
    algebraic_extension_no_new_algClosed_constants
      (fun a ha => hc a ha) (IsAlgebraic.of_finite L x) h0
  have hSpan := PV_formalDifferentialVelocity_spans A Y Yi hL hR hY hgen hc hc₀ hK
  have hzH : IsAlgebraic (Algebra.adjoin F ({yH} : Set H)) zH :=
    isAlgebraic_adjoin_reflect_of_transcendental j hyt hzY
  have hyH : IsAlgebraic (Algebra.adjoin F ({zH} : Set H)) yH :=
    isAlgebraic_adjoin_reflect_of_transcendental j hzt hyZ
  have hy0H : yH≠0 := fun h => hy0 (congrArg Subtype.val h)
  have hA := (PV_finiteExtension_logPair_algebraic hcy hSpan hy0H hlogH hzH hyH).1
  exact hyt (hA.algHom j)

#print axioms PV_closedStage_no_logPair
end Vienna08
