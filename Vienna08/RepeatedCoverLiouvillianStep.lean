module
public import Vienna08.LiouvillianFirstStage
public import Vienna08.AlgebraicDifferentialExtension
public import Vienna08.RepeatedCoverActualEvaluation

@[expose] public section

open Differential
open scoped RatFunc

namespace Vienna08

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]

theorem rationalParamDerivation_const (a : F) :
    rationalParamDerivation F (algebraMap F (RatFunc F) a) = 0 := by
  rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C,rationalParamDerivation_polynomial,
    Polynomial.derivative_C,map_zero]

theorem exists_vertical_rational_derivation {t : E} (ht : Transcendental F t)
    (hA : ∀ w : E, IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w) :
    ∃ V : Derivation ℤ E E, V t = 1 ∧ ∀ c : F, V (algebraMap F E c) = 0 := by
  let e := evalTranscendentalRatFunc t ht
  let B := RatFunc F
  letI : Differential B := ⟨rationalParamDerivation F⟩
  letI : Algebra B E := e.toRingHom.toAlgebra
  letI : Algebra.IsAlgebraic B E := ⟨fun w =>
    isAlgebraic_ratFunc_of_adjoin ht (IntermediateField.isAlgebraic_adjoin_iff.mpr (hA w))⟩
  letI : Differential E := differentialAlgebraicExtension B E
  letI : DifferentialAlgebra B E := differentialAlgebra_of_algebraicExtension
  refine ⟨Differential.deriv,?_,?_⟩
  · have he : algebraMap B E RatFunc.X = t := evalTranscendentalRatFunc_X t ht
    rw [← he,DifferentialAlgebra.deriv_algebraMap]
    change algebraMap B E (rationalParamDerivation F RatFunc.X) = 1
    rw [rationalParamDerivation_X,map_one]
  · intro c
    have he : algebraMap B E (algebraMap F B c) = algebraMap F E c := e.commutes c
    rw [← he,DifferentialAlgebra.deriv_algebraMap]
    change algebraMap B E (rationalParamDerivation F (algebraMap F B c)) = 0
    rw [rationalParamDerivation_const,map_zero]

theorem logarithmic_pair_no_primitive_or_exponential_step
    (D : Derivation ℤ E E) {t y z : E} (ht : Transcendental F t)
    (hy : Transcendental F y) (hz : Transcendental F z)
    (hA : ∀ w : E, IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w)
    (hDC : ∀ c : F, ∃ d : F, D (algebraMap F E c) = algebraMap F E d)
    (hDt : (∃ a : F, D t = algebraMap F E a) ∨
      (∃ a : F, D t = algebraMap F E a * t))
    (hconst : ∀ c, D c = 0 → ∃ c₀ : F, algebraMap F E c₀ = c)
    (hlog : D z = D y/y) : False := by
  obtain ⟨V,hVt,hVC⟩ := exists_vertical_rational_derivation ht hA
  rcases hDt with hDt|hDt
  · exact additive_first_stage_no_new_constants D V ht hy hA hDC hVC hVt hDt hconst hlog
  · let W : Derivation ℤ E E := t • V
    have hWt : W t = t := by change t * V t = t; rw [hVt,mul_one]
    have hWC (c : F) : W (algebraMap F E c) = 0 := by
      change t * V (algebraMap F E c) = 0
      rw [hVC,mul_zero]
    exact multiplicative_first_stage_no_new_constants D W ht hy hz hA hDC hWC hWt hDt hconst hlog

/-- For the manuscript's actual algebraic curve, a first nonalgebraic
occurrence of the logarithmic pair cannot arise from either of the two
Liouvillian transcendental adjunctions. -/
theorem repeatedCover_no_Liouvillian_step [IsAlgClosed F] {K : Type*} [Field K]
    [CharZero K] [Algebra K F] {u : F} (hu : Transcendental K u)
    (D : Derivation ℤ E E) {t x s r : E} (ht : Transcendental F t) (hx : 1+x ≠ 0)
    (h : (5/4)*s^2-(algebraMap F E u)*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 = 0)
    (hr : r^2 = x^2+s^2) (hnt : ¬ (IsAlgebraic F x ∧ IsAlgebraic F s))
    (hA : ∀ w : E, IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w)
    (hDC : ∀ c : F, ∃ d : F, D (algebraMap F E c) = algebraMap F E d)
    (hDt : (∃ a : F, D t = algebraMap F E a) ∨
      (∃ a : F, D t = algebraMap F E a * t))
    (hconst : ∀ c, D c = 0 → ∃ c₀ : F, algebraMap F E c₀ = c)
    (hlog : D (repeatedRelativeZ (algebraMap F E u) x s r) =
      D (repeatedRelativeY r)/repeatedRelativeY r) : False := by
  obtain ⟨hy,hz⟩ := actual_cover_pair_transcendental hu hx h hr hnt
  exact logarithmic_pair_no_primitive_or_exponential_step D ht hy hz hA hDC hDt hconst hlog

end Vienna08
