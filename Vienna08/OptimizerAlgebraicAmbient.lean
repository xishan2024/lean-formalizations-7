module
public import Vienna08.OptimizerComplexConstantField
public import Vienna08.RepeatedCoverActualEvaluation

@[expose] public section

open Differential Filter
open scoped RatFunc Topology

namespace Vienna08

theorem realParameterGerm_transcendental (u : ℝ) :
    Transcendental ℝ (realParameterGerm u) := by
  apply transcendental_of_nonzero_const_deriv
  · rw [realParameterGerm_deriv]; exact one_ne_zero
  · exact deriv_realMeromorphicConst u

theorem repeatedMeromorphic_XS_not_both_algebraic_in_closure {u : ℝ}
    (hu : RepeatedParameter u) (hd : deriv repeatedOptimumY u ≠ 0) :
    let J := IsScalarTower.toAlgHom ℝ (RealMeromorphicGerm u) (AlgebraicGermField u)
    let t := J (realParameterGerm u)
    let ht : Transcendental ℝ t := fun h =>
      realParameterGerm_transcendental u ((isAlgebraic_algHom_iff J J.injective).mp h)
    letI : Algebra (RatFunc ℝ) (AlgebraicGermField u) :=
      (evalTranscendentalRatFunc t ht).toRingHom.toAlgebra
    ¬ (IsAlgebraic (RatFunc ℝ) (J (repeatedMeromorphicX hu)) ∧
      IsAlgebraic (RatFunc ℝ) (J (repeatedMeromorphicS hu))) := by
  intro J t ht h
  have ht' := realParameterGerm_transcendental u
  have hx := (isAlgebraic_ratFunc_eval_map_iff J ht' ht).mp h.1
  have hs := (isAlgebraic_ratFunc_eval_map_iff J ht' ht).mp h.2
  apply repeatedOptimizer_not_algebraic_over_input hu hd
  exact ⟨IntermediateField.isAlgebraic_adjoin_iff.mp (isAlgebraic_adjoin_of_ratFunc ht' hx),
    IntermediateField.isAlgebraic_adjoin_iff.mp (isAlgebraic_adjoin_of_ratFunc ht' hs)⟩

/-- The exact manuscript equations inside the algebraic closure of the
actual meromorphic branch, with the original differential. -/
theorem algebraicGerm_optimizer_branch {u : ℝ} (hu : RepeatedParameter u) :
    let j := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u)
    let t := j (realParameterGerm u)
    let x := j (repeatedMeromorphicX hu)
    let s := j (repeatedMeromorphicS hu)
    let r := j (repeatedMeromorphicR hu)
    1+x ≠ 0 ∧
    (5/4)*s^2-t*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 = 0 ∧
    r^2 = x^2+s^2 ∧
    (repeatedRelativeZ t x s r)′ = (repeatedRelativeY r)′ / repeatedRelativeY r := by
  let j := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u)
  let t := j (realParameterGerm u)
  let x := j (repeatedMeromorphicX hu)
  let s := j (repeatedMeromorphicS hu)
  let r := j (repeatedMeromorphicR hu)
  have hx : (1 : RealMeromorphicGerm u)+repeatedMeromorphicX hu ≠ 0 := by
    intro h
    have he := congrArg Subtype.val h
    have hp : ((fun v => 1+(repeatedOptimumZ v).1) : Germ (𝓝[≠] u) ℝ) =
        ((0 : ℝ → ℝ) : Germ (𝓝[≠] u) ℝ) := he
    have hq := Germ.coe_eq.mp hp
    have ho : IsOpen {v | RepeatedParameter v} := isOpen_Ioo
    have h₀ : ∀ᶠ v in 𝓝[≠] u, RepeatedParameter v :=
      eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hu)
    exact ((hq.and h₀).mono fun v hv =>
      (show 0 < 1+(repeatedOptimumZ v).1 by linarith [(repeatedOptimumZ_spec hv.2).1.1]).ne' hv.1).exists.choose_spec
  have hcon := congrArg j (repeatedMeromorphic_conic hu)
  have hsq := congrArg j (repeatedMeromorphicR_sq hu)
  have hY : j (repeatedMeromorphicY hu) = repeatedRelativeY r := by
    rw [repeatedMeromorphicY_formula,map_div₀,map_add,map_sub,map_one]
    rfl
  have hZ : j (repeatedMeromorphicZ hu) = repeatedRelativeZ t x s r := by
    rw [repeatedMeromorphicZ_formula]
    simp only [map_div₀,map_mul,map_add,map_sub,map_one,map_ofNat,
      ← IsScalarTower.algebraMap_apply ℝ (RealMeromorphicGerm u) (AlgebraicGermField u),
      map_div₀,map_one,map_ofNat,repeatedRelativeZ]
    change 2*r*s*(x-1/4)/(x*(1+x)*(1/2*s-t*x)) =
      2*r*(s*(x-1/4)/((1/2*s-t*x)*x*(1+x)))
    conv_rhs => rw [← mul_div_assoc]
    congr 1 <;> ring
  refine ⟨?_,?_,?_,?_⟩
  · change 1+j (repeatedMeromorphicX hu) ≠ 0
    rw [← map_one j,← map_add, map_ne_zero_iff j j.injective]
    exact hx
  · simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,
      ← IsScalarTower.algebraMap_apply ℝ (RealMeromorphicGerm u) (AlgebraicGermField u),
      map_div₀,map_ofNat] at hcon
    change (1+1/4)*s^2-t*(1+x)*s+(1+1/4-1/2)*x^2+(1-1/2)*x-1/4=0 at hcon
    exact repeatedConic_coefficients_normalized hcon
  · simpa only [map_pow,map_add] using hsq
  · rw [← hZ,← hY]
    have hdz := DifferentialAlgebra.deriv_algebraMap
      (A := RealMeromorphicGerm u) (B := AlgebraicGermField u) (repeatedMeromorphicZ hu)
    have hdy := DifferentialAlgebra.deriv_algebraMap
      (A := RealMeromorphicGerm u) (B := AlgebraicGermField u) (repeatedMeromorphicY hu)
    change (j (repeatedMeromorphicZ hu))′ = j (repeatedMeromorphicZ hu)′ at hdz
    change (j (repeatedMeromorphicY hu))′ = j (repeatedMeromorphicY hu)′ at hdy
    rw [hdz,hdy,repeatedMeromorphic_log_deriv,map_div₀]

end Vienna08
