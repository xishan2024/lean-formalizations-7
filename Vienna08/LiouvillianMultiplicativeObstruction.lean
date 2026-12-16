module
public import Vienna08.RationalInfinityLogObstruction
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

open Differential
open scoped BigOperators RatFunc

namespace Vienna08

section Norm

variable {B E : Type*} [Field B] [CharZero B] [Field E] [Algebra B E]
variable [Differential B] [Differential E] [DifferentialAlgebra B E]
variable [FiniteDimensional B E] [IsGalois B E]

theorem galois_logDeriv_norm (x : E) (hx : x ≠ 0) :
    algebraMap B E (Differential.logDeriv (Algebra.norm B x)) =
      ∑ σ : E ≃ₐ[B] E, Differential.logDeriv (σ x) := by
  have he : algebraMap B E (Differential.logDeriv (Algebra.norm B x)) =
      Differential.logDeriv (algebraMap B E (Algebra.norm B x)) := by
    unfold Differential.logDeriv
    rw [map_div₀,DifferentialAlgebra.deriv_algebraMap]
  rw [he,Algebra.norm_eq_prod_automorphisms]
  exact logDeriv_prod _ _ _ (fun σ _ => (map_ne_zero σ).mpr hx)

theorem galois_logDeriv_summed {f g : E} (hf : f ≠ 0) (hg : g ≠ 0) {a b : B}
    (h : Differential.logDeriv f + algebraMap B E a * Differential.logDeriv g = algebraMap B E b) :
    Differential.logDeriv (Algebra.norm B f) + a*Differential.logDeriv (Algebra.norm B g) =
      (Fintype.card (E ≃ₐ[B] E) : B)*b := by
  apply (algebraMap B E).injective
  rw [map_add,map_mul,map_mul,galois_logDeriv_norm f hf,galois_logDeriv_norm g hg,
    Finset.mul_sum,← Finset.sum_add_distrib]
  have hs (σ : E ≃ₐ[B] E) : Differential.logDeriv (σ f) + algebraMap B E a*Differential.logDeriv (σ g) =
      algebraMap B E b := by
    have he (x : E) : σ (Differential.logDeriv x) = Differential.logDeriv (σ x) := by
      unfold Differential.logDeriv
      rw [map_div₀,algEquiv_deriv σ x (Algebra.IsSeparable.isSeparable B x)]
    have hh := congrArg σ h
    simpa only [map_add,map_mul,he,AlgEquiv.commutes] using hh
  simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,map_natCast]

end Norm

/-- Sums of logarithmic derivatives cannot equal one in any finite
differential-algebraic extension of the rational field of the normalized
relative parameter. Norms descend the equation before using infinity. -/
theorem algebraic_ext_logDerivs_ne_one {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra (RatFunc F) E] [Differential E]
    [FiniteDimensional (RatFunc F) E]
    (hD : letI : Differential (RatFunc F) := ⟨rationalParamDerivation F⟩
      DifferentialAlgebra (RatFunc F) E)
    {f g : E} (hf : f ≠ 0) (hg : g ≠ 0) (a : F) :
    Differential.logDeriv f + algebraMap (RatFunc F) E (algebraMap F (RatFunc F) a)*Differential.logDeriv g ≠ 1 := by
  let B := RatFunc F
  letI : Differential B := ⟨rationalParamDerivation F⟩
  letI : DifferentialAlgebra B E := hD
  let N := IntermediateField.normalClosure B E (AlgebraicClosure E)
  letI : Differential N := differentialFiniteDimensional B N
  letI : DifferentialAlgebra B N := differentialAlgebraFiniteDimensional
  haveI : IsGalois B N := by dsimp [N]; infer_instance
  let j : E →ₐ[B] N := IsScalarTower.toAlgHom B E N
  intro he
  have hp (x : E) : j (Differential.logDeriv x) = Differential.logDeriv (j x) := by
    unfold Differential.logDeriv
    rw [map_div₀,algHom_deriv j j.injective x (Algebra.IsSeparable.isSeparable B x)]
  have hh : Differential.logDeriv (j f) + algebraMap B N (algebraMap F B a) * Differential.logDeriv (j g) =
      algebraMap B N 1 := by
    have h := congrArg j he
    change j (Differential.logDeriv f + algebraMap B E (algebraMap F B a) *
      Differential.logDeriv g) = j 1 at h
    rw [map_add,map_mul,j.commutes,hp,hp,map_one] at h
    rwa [map_one]
  have hjf : j f ≠ 0 := fun h => hf (j.injective (h.trans (map_zero j).symm))
  have hjg : j g ≠ 0 := fun h => hg (j.injective (h.trans (map_zero j).symm))
  have hh' := galois_logDeriv_summed hjf hjg hh
  let n := Fintype.card (N ≃ₐ[B] N)
  have hn : n ≠ 0 := Fintype.card_ne_zero
  apply rational_sum_logDerivs_ne_const (Algebra.norm B (j f)) (Algebra.norm B (j g))
    a (n : F) (Nat.cast_ne_zero.mpr hn)
  change Differential.logDeriv (Algebra.norm B (j f)) + algebraMap F B a*Differential.logDeriv (Algebra.norm B (j g)) =
    algebraMap F B (n : F)
  rw [map_natCast]
  simpa only [mul_one] using hh'

theorem algebraic_ext_logDerivs_ne_one_of_isAlgebraic {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra (RatFunc F) E] [Differential E]
    (hA : Algebra.IsAlgebraic (RatFunc F) E)
    (hD : letI : Differential (RatFunc F) := ⟨rationalParamDerivation F⟩
      DifferentialAlgebra (RatFunc F) E)
    {f g : E} (hf : f ≠ 0) (hg : g ≠ 0) (a : F) :
    Differential.logDeriv f +
       algebraMap (RatFunc F) E (algebraMap F (RatFunc F) a)*Differential.logDeriv g ≠ 1 := by
  let B := RatFunc F
  letI : Differential B := ⟨rationalParamDerivation F⟩
  letI : DifferentialAlgebra B E := hD
  let L : IntermediateField B E := IntermediateField.adjoin B ({f,g} : Set E)
  let x : L := ⟨f,IntermediateField.subset_adjoin B _ (Set.mem_insert _ _)⟩
  let y : L := ⟨g,IntermediateField.subset_adjoin B _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  letI : FiniteDimensional B L :=
    IntermediateField.finiteDimensional_adjoin_pair (hA.isAlgebraic f).isIntegral
      (hA.isAlgebraic g).isIntegral
  letI : Differential L := differentialFiniteDimensional B L
  letI : DifferentialAlgebra B L := differentialAlgebraFiniteDimensional
  have hmap (a : L) : L.val (Differential.logDeriv a) = Differential.logDeriv (L.val a) := by
    unfold Differential.logDeriv
    rw [map_div₀,algHom_deriv L.val L.val.injective a (Algebra.IsSeparable.isSeparable B a)]
  have hxn : x ≠ 0 := fun h => hf (congrArg Subtype.val h)
  have hyn : y ≠ 0 := fun h => hg (congrArg Subtype.val h)
  intro he
  apply algebraic_ext_logDerivs_ne_one (F := F) (E := L) differentialAlgebraFiniteDimensional hxn hyn a
  apply L.val.injective
  change L.val (Differential.logDeriv x + algebraMap B L (algebraMap F B a) *
    Differential.logDeriv y) = L.val 1
  rw [map_add,map_mul,map_one]
  change L.val (Differential.logDeriv x) + L.val (algebraMap B L (algebraMap F B a)) *
    L.val (Differential.logDeriv y) = 1
  rw [hmap,hmap,L.val.commutes]
  exact he

theorem multiplicative_first_stage_log_pair_impossible {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] (V : Derivation ℤ E E)
    {t y z : E} (ht₀ : t ≠ 0) (hy₀ : y ≠ 0) (hz : Transcendental F z)
    (hA : ∀ w : E, IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w)
    (hVC : ∀ c : F, V (algebraMap F E c) = 0) (hVt : V t = t)
    {a : F} (he : V z = V y/y + algebraMap F E a) : False := by
  letI : Differential E := ⟨V⟩
  have hVz : V z ≠ 0 :=
    nonconstant_deriv_ne_of_algebraic_over_moving (show t′ ≠ 0 by change V t ≠ 0; rwa [hVt]) hz (hA z) hVC
  let W : Derivation ℤ E E := (V z)⁻¹ • V
  letI : Differential E := ⟨W⟩
  let e := evalTranscendentalRatFunc z hz
  letI : Algebra (RatFunc F) E := e.toRingHom.toAlgebra
  have hz' : z′ = 1 := inv_mul_cancel₀ hVz
  have hW (c : F) : ((algebraMap F E) c)′ = 0 := by
    change (V z)⁻¹ * V ((algebraMap F E) c) = 0
    rw [hVC,mul_zero]
  letI : Differential (RatFunc F) := ⟨rationalParamDerivation F⟩
  have hD : DifferentialAlgebra (RatFunc F) E :=
    ⟨evalTranscendentalRatFunc_derivative hz hz' hW⟩
  have hA' : Algebra.IsAlgebraic (RatFunc F) E := ⟨fun w =>
    isAlgebraic_ratFunc_of_adjoin hz (IntermediateField.isAlgebraic_adjoin_iff.mpr
      (isAlgebraic_transfer_singleton hz (hA z) (hA w)))⟩
  apply algebraic_ext_logDerivs_ne_one_of_isAlgebraic hA' hD hy₀ ht₀ a
  change (V z)⁻¹*V y/y + e (algebraMap F (RatFunc F) a)*((V z)⁻¹*V t/t) = 1
  rw [e.commutes,hVt,mul_div_cancel_right₀ _ ht₀,mul_div_assoc,
    mul_comm (algebraMap F E a) ((V z)⁻¹),← mul_add,← he,inv_mul_cancel₀ hVz]

end Vienna08
