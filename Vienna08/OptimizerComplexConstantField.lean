module
public import Vienna08.MeromorphicGermConstants
public import Vienna08.LiouvillianAdditiveObstruction
public import Vienna08.RepeatedSlopeNonalgebraic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

open Differential Filter
open scoped Topology

namespace Vienna08

instance (u : ℝ) : CharZero (RealMeromorphicGerm u) :=
  charZero_of_injective_algebraMap (algebraMap ℝ (RealMeromorphicGerm u)).injective

abbrev AlgebraicGermField (u : ℝ) := AlgebraicClosure (RealMeromorphicGerm u)

noncomputable def complexConstantGermEmbedding (u : ℝ) : ℂ →ₐ[ℝ] AlgebraicGermField u := by
  letI : Algebra.IsAlgebraic ℝ ℂ := Algebra.IsAlgebraic.of_finite _ _
  exact IsAlgClosed.lift

noncomputable instance (u : ℝ) : Algebra ℂ (AlgebraicGermField u) :=
  (complexConstantGermEmbedding u).toRingHom.toAlgebra

instance (u : ℝ) : IsScalarTower ℝ ℂ (AlgebraicGermField u) :=
  IsScalarTower.of_algebraMap_eq fun c => ((complexConstantGermEmbedding u).commutes c).symm

noncomputable instance (u : ℝ) : Differential (AlgebraicGermField u) :=
  differentialAlgebraicExtension (RealMeromorphicGerm u) (AlgebraicGermField u)

instance (u : ℝ) : DifferentialAlgebra (RealMeromorphicGerm u) (AlgebraicGermField u) :=
  differentialAlgebra_of_algebraicExtension

theorem algebraicGerm_real_constant_deriv (u : ℝ) (c : ℝ) :
    ((algebraMap ℝ (AlgebraicGermField u)) c)′ = 0 := by
  rw [IsScalarTower.algebraMap_apply ℝ (RealMeromorphicGerm u) (AlgebraicGermField u),
    DifferentialAlgebra.deriv_algebraMap,deriv_realMeromorphicConst,map_zero]

theorem algebraicGerm_complex_constant_deriv (u : ℝ) (c : ℂ) :
    ((algebraMap ℂ (AlgebraicGermField u)) c)′ = 0 := by
  have hc : IsAlgebraic ℝ c := IsAlgebraic.of_finite ℝ c
  have hA : IsAlgebraic ℝ (algebraMap ℂ (AlgebraicGermField u) c) :=
    hc.algHom (complexConstantGermEmbedding u)
  exact algebraic_deriv_zero_of_const_coeffs hA (algebraicGerm_real_constant_deriv u)

/-- Algebraic closure of the actual real germ field has exactly the
embedded complex constants. -/
theorem algebraicGerm_only_complex_constants (u : ℝ) {x : AlgebraicGermField u}
    (hx : x′ = 0) : ∃ c : ℂ, algebraMap ℂ (AlgebraicGermField u) c = x := by
  have hR : IsAlgebraic ℝ x :=
    algebraic_extension_constants_are_algebraic (@realMeromorphicGerm_constants u)
      (Algebra.IsAlgebraic.isAlgebraic x) hx
  have hc : IsAlgebraic ℂ x := hR.extendScalars (algebraMap ℝ ℂ).injective
  let L := IntermediateField.adjoin ℂ ({x} : Set (AlgebraicGermField u))
  letI : Algebra.IsAlgebraic ℂ L := IntermediateField.isAlgebraic_adjoin_simple hc.isIntegral
  have hL : L = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L
  have hM : x ∈ (⊥ : IntermediateField ℂ (AlgebraicGermField u)) := by
    rw [← hL]
    exact IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  exact hM

theorem realParameterGerm_deriv (u : ℝ) : (realParameterGerm u)′ = 1 := by
  apply Subtype.ext
  change ((deriv (id : ℝ → ℝ) : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ) = 1
  rw [show deriv (id : ℝ → ℝ) = (1 : ℝ → ℝ) by ext x; simp]
  rfl

theorem algebraicGerm_parameter_transcendental (u : ℝ) :
    Transcendental ℂ (algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u) (realParameterGerm u)) := by
  apply transcendental_of_nonzero_const_deriv
  · rw [DifferentialAlgebra.deriv_algebraMap,realParameterGerm_deriv,map_one]
    exact one_ne_zero
  · exact algebraicGerm_complex_constant_deriv u

end Vienna08
