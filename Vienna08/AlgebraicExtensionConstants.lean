module
public import Vienna08.AlgebraicDifferentialExtension
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

open Differential Polynomial

namespace Vienna08

variable {K F E : Type*} [Field K] [Field F] [CharZero F] [Field E]
variable [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
variable [Differential F] [Differential E] [DifferentialAlgebra F E]

theorem minpoly_coeff_deriv_zero {x : E} (hx : IsAlgebraic F x) (hd : x′ = 0) :
    ∀ n, ((minpoly F x).coeff n)′ = 0 := by
  let p := minpoly F x
  have hp : p.Monic := minpoly.monic hx.isIntegral
  have hD := deriv_aeval_eq x p
  rw [show aeval x p = 0 from minpoly.aeval F x,Derivation.map_zero,hd,mul_zero,add_zero] at hD
  have hdeg : (Differential.mapCoeffs p).degree < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero,Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    rw [Differential.coeff_mapCoeffs]
    rcases eq_or_lt_of_le hn with h|h
    · rw [← h,hp.coeff_natDegree,Derivation.map_one_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h,Derivation.map_zero]
  have hz : Differential.mapCoeffs p = 0 := by
    by_contra hne
    exact (not_lt_of_ge (Polynomial.degree_le_of_dvd (minpoly.dvd F x hD.symm) hne)) hdeg
  intro n
  change (p.coeff n)′ = 0
  rw [← Differential.coeff_mapCoeffs,hz,coeff_zero]

/-- Constants of an algebraic differential extension are algebraic over the
old constant field. An algebraically closed old constant field therefore
cannot acquire new constants even in an infinite algebraic extension. -/
theorem algebraic_extension_constants_are_algebraic
    (hconst : ∀ c : F, c′ = 0 → ∃ b : K, algebraMap K F b = c)
    {x : E} (hx : IsAlgebraic F x) (hd : x′ = 0) : IsAlgebraic K x := by
  let p := minpoly F x
  have hp := minpoly.monic hx.isIntegral
  have hl : p ∈ Polynomial.lifts (algebraMap K F) := by
    apply (Polynomial.lifts_iff_coeff_lifts p).mpr
    exact fun n => hconst _ (minpoly_coeff_deriv_zero hx hd n)
  obtain ⟨q,hq⟩ := hl
  change q.map (algebraMap K F) = p at hq
  refine ⟨q,?_ ,?_⟩
  · intro hz
    rw [hz,Polynomial.map_zero] at hq
    exact hp.ne_zero hq.symm
  · have he : aeval x p = 0 := minpoly.aeval F x
    rw [← hq,aeval_def,Polynomial.eval₂_map,← IsScalarTower.algebraMap_eq K F E] at he
    exact he

theorem algebraic_extension_no_new_algClosed_constants [IsAlgClosed K]
    (hconst : ∀ c : F, c′ = 0 → ∃ b : K, algebraMap K F b = c)
    {x : E} (hx : IsAlgebraic F x) (hd : x′ = 0) :
    ∃ b : K, algebraMap K E b = x := by
  have hA := algebraic_extension_constants_are_algebraic hconst hx hd
  let L := IntermediateField.adjoin K ({x} : Set E)
  letI : Algebra.IsAlgebraic K L := IntermediateField.isAlgebraic_adjoin_simple hA.isIntegral
  have hL : L = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L
  have he : x ∈ (⊥ : IntermediateField K E) := by
    rw [← hL]
    exact IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
  exact he

end Vienna08
