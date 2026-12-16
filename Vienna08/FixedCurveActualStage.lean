module
public import Vienna08.OneVariableFiniteTower
public import Vienna08.FixedCurveTraceNormRelation
public import Vienna08.FixedCurvePolePullback
public import Vienna08.FixedCurveSemilinearDerivation

@[expose] public section
open HahnSeries
open Polynomial
open scoped TensorProduct LaurentSeries
namespace Vienna08

variable {K F C B E S : Type*} [Field K] [Field F] [Field C] [Field B] [Field E] [Field S]
  [CharZero K] [CharZero F] [CharZero B] [CharZero E] [IsAlgClosed K] [IsAlgClosed F]
  [Algebra K F] [Algebra K C] [Algebra K B] [Algebra K E] [Algebra K S]
  [Algebra F B] [Algebra F E] [Algebra F S] [Algebra B E] [Algebra C B] [Algebra C E]
  [Algebra (F ⊗[K] C) B] [IsFractionRing (F ⊗[K] C) B]
  [IsScalarTower F (F ⊗[K] C) B] [IsScalarTower K (F ⊗[K] C) B]
  [IsScalarTower K F B] [IsScalarTower K F E] [IsScalarTower K F S] [IsScalarTower K C B]
  [IsScalarTower K C E] [IsScalarTower K B E] [IsScalarTower F B E] [IsScalarTower C B E]
  [FiniteDimensional B E]

/-- The actual inverse fixed-curve stage is impossible for the
optimizer pair with the two certified poles. The relative curve
derivation, semilinear action, normalization and residue argument
are constructed in the proof. -/
theorem fixedCurve_actualStage_normalized_relation
    (t : C) (ht : Transcendental K t)
    (hC : ∀ x : C, IsAlgebraic (Algebra.adjoin K ({t} : Set C)) x)
    (hcB : ∀ c : C, algebraMap C B c = algebraMap (F ⊗[K] C) B
      ((Algebra.TensorProduct.includeRight : C →ₐ[K] F ⊗[K] C) c))
    (d : Derivation ℤ C C) (hdt : d t≠0) (hdC : ∀ c : K, d (algebraMap K C c)=0)
    (D : Derivation ℤ E E) (a : F) (hDF : ∀ x : F,D (algebraMap F E x) ∈ (algebraMap F E).range)
    (hDC : ∀ x : C,D (algebraMap C E x)=algebraMap F E a*algebraMap C E (d x))
    (hconst : ∀ x : E,D x=0 → x ∈ (algebraMap K E).range)
    {y z : E} (hy : y≠0) (hlog : D z=D y/y) :
    let m := Module.finrank B E
    ∃ (b c : F) (p : (Polynomial K)[X]), c≠0 ∧ p≠0 ∧
      p.eval₂ (Polynomial.aeval (algebraMap F E c*y^m)).toRingHom
        ((m:E)*z+algebraMap F E b)=0 := by
  let A := F ⊗[K] C
  let tB := algebraMap C B t
  have htB : Transcendental F tB := by
    change Transcendental F (algebraMap C B t)
    rw [hcB]
    exact fixedCurve_transcendental_transport ht
  have hAB : ∀ x : B, IsAlgebraic (Algebra.adjoin F ({tB} : Set B)) x := by
    change ∀ x : B, IsAlgebraic (Algebra.adjoin F ({algebraMap C B t} : Set B)) x
    rw [hcB]
    exact fixedCurve_relativeAlgebraicity_transport t hC
  obtain ⟨δB,hδBF,hδBC⟩ := fixedCurve_relativeDerivation_lift (F:=F) (E:=B) d t hC hdC htB
  letI : Differential B := ⟨δB⟩
  letI : Differential E := differentialAlgebraicExtension B E
  letI : DifferentialAlgebra B E := differentialAlgebra_of_algebraicExtension
  let δE : Derivation ℤ E E := Differential.deriv
  have hδEF (x : F) : δE (algebraMap F E x)=0 := by
    rw [IsScalarTower.algebraMap_apply F B E]
    change Differential.deriv (algebraMap B E (algebraMap F B x))=0
    rw [deriv_algebraMap]
    change algebraMap B E (δB (algebraMap F B x)) = 0
    rw [hδBF,map_zero]
  have hδEC (x : C) : δE (algebraMap C E x)=algebraMap C E (d x) := by
    rw [IsScalarTower.algebraMap_apply C B E,IsScalarTower.algebraMap_apply C B E]
    change Differential.deriv (algebraMap B E (algebraMap C B x))=_
    rw [deriv_algebraMap]
    exact congrArg (algebraMap B E) (hδBC x)
  have htE : Transcendental F (algebraMap C E t) := by
    rw [IsScalarTower.algebraMap_apply C B E,transcendental_iff_injective]
    have hcomp : (Polynomial.aeval (R:=F) (algebraMap B E tB)) =
        (IsScalarTower.toAlgHom F B E).comp (Polynomial.aeval (R:=F) tB) := by ext; simp
    rw [hcomp]
    exact (algebraMap B E).injective.comp (transcendental_iff_injective.mp htB)
  have hAE (x : E) : IsAlgebraic (Algebra.adjoin F ({algebraMap B E tB} : Set E)) x :=
    oneVariable_finiteTower_algebraic tB hAB x
  have hCom : Function.Commute D δE := by
    apply fixedCurve_derivations_commute_of_inverse D δE d t a htE _ hDF hδEF hδEC hDC
    rw [IsScalarTower.algebraMap_apply C B E]
    exact hAE
  obtain ⟨c₀,hc₀⟩ := commuting_exact_log_relation_constant D δE hCom hconst hlog
  have hσC (σ : F ≃ₐ[K] F) (x : C) :
      fixedCurve_fractionAutomorphism (C:=C) σ (algebraMap C B x)=algebraMap C B x := by
    rw [hcB, fixedCurve_fractionAutomorphism,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    apply congrArg (algebraMap A B)
    change (Algebra.TensorProduct.congr σ (AlgEquiv.refl : C ≃ₐ[K] C)) ((1:F) ⊗ₜ[K] x) = _
    rw [Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul,map_one]
    rfl
  have hσF (σ : F ≃ₐ[K] F) (x : F) :
      fixedCurve_fractionAutomorphism (C:=C) σ (algebraMap F B x)=algebraMap F B (σ x) := by
    rw [IsScalarTower.algebraMap_apply F A B,IsScalarTower.algebraMap_apply F A B,
      fixedCurve_fractionAutomorphism,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    apply congrArg (algebraMap A B)
    change (Algebra.TensorProduct.congr σ (AlgEquiv.refl : C ≃ₐ[K] C)) (x ⊗ₜ[K] (1:C)) = _
    rw [Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul]
    rfl
  have hσK (σ : F ≃ₐ[K] F) (x : K) :
      fixedCurve_fractionAutomorphism (C:=C) σ (algebraMap K B x)=algebraMap K B x := by
    rw [IsScalarTower.algebraMap_apply K C B,hσC]
  have hσD (σ : F ≃ₐ[K] F) (x : B) :
      fixedCurve_fractionAutomorphism (C:=C) σ (δB x)=δB (fixedCurve_fractionAutomorphism (C:=C) σ x) := by
    apply semilinear_relativeDerivation_commutes δB _ σ.toRingEquiv hδBF (hσF σ) tB
    · exact hσC σ t
    · change fixedCurve_fractionAutomorphism (C:=C) σ (δB (algebraMap C B t)) =
        δB (algebraMap C B t)
      rw [hδBC,hσC]
    · exact hAB
  have hCB (k : K) : algebraMap A B ((Algebra.TensorProduct.includeRight : C →ₐ[K] F ⊗[K] C)
      (algebraMap K C k))=algebraMap K B k := by
    rw [← hcB,← IsScalarTower.algebraMap_apply K C B]
  have htn : δB tB≠0 := by
    change δB (algebraMap C B t)≠0
    rw [hδBC]
    exact (map_ne_zero (algebraMap C B)).mpr hdt
  have htEn : δE (algebraMap B E tB)≠0 := by
    change Differential.deriv (algebraMap B E tB)≠0
    rw [deriv_algebraMap]
    exact (map_ne_zero (algebraMap B E)).mpr htn
  exact fixedCurve_traceNorm_normalized_relation tB htn htEn hAB hAE
    hδBF hσD hσK hCB t hC hy hc₀

/-- The actual inverse fixed-curve stage is impossible for the
optimizer pair with the two certified poles. The relative curve
derivation, semilinear action, normalization and residue argument
are constructed in the proof. -/
theorem fixedCurve_actualStage_no_logPair
    (t : C) (ht : Transcendental K t)
    (hC : ∀ x : C, IsAlgebraic (Algebra.adjoin K ({t} : Set C)) x)
    (hcB : ∀ c : C, algebraMap C B c = algebraMap (F ⊗[K] C) B
      ((Algebra.TensorProduct.includeRight : C →ₐ[K] F ⊗[K] C) c))
    (d : Derivation ℤ C C) (hdt : d t≠0) (hdC : ∀ c : K, d (algebraMap K C c)=0)
    (D : Derivation ℤ E E) (a : F) (hDF : ∀ x : F,D (algebraMap F E x) ∈ (algebraMap F E).range)
    (hDC : ∀ x : C,D (algebraMap C E x)=algebraMap F E a*algebraMap C E (d x))
    (hconst : ∀ x : E,D x=0 → x ∈ (algebraMap K E).range)
    (j : S →ₐ[F] E) (e₁ e₂ : S →ₐ[F] F⸨X⸩) (y z : S) (hy0 : y≠0)
    (hy₁ : 0≤(e₁ y).order) (hy₂ : 0≤(e₂ y).order)
    (hz₁ : (e₁ z).order<0) (hz₂ : (e₂ z).order<0)
    (hr : Transcendental K ((e₁ y).coeff 0 / (e₂ y).coeff 0))
    (hlog : D (j z)=D (j y)/(j y)) : False := by
  obtain ⟨b,c,p,hc,hp,hrel⟩ := fixedCurve_actualStage_normalized_relation (B:=B)
    t ht hC hcB d hdt hdC D a hDF hDC hconst ((map_ne_zero j).mpr hy0) hlog
  exact fixedCurve_normalized_twoPole_pullback j e₁ e₂ y z hy₁ hy₂ hz₁ hz₂ hr
    (Module.finrank B E) Module.finrank_pos b c hc p hp hrel

#print axioms fixedCurve_actualStage_normalized_relation
#print axioms fixedCurve_actualStage_no_logPair
end Vienna08
