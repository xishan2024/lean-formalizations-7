module
public import Vienna08.OptimizerAlgebraicAmbient
public import Vienna08.ClosedLiouvillianTower

@[expose] public section

open Differential
open scoped RatFunc

namespace Vienna08

noncomputable def optimizerAmbientMap (u : ℝ) :
    RealMeromorphicGerm u →ₐ[ℝ] AlgebraicGermField u :=
  IsScalarTower.toAlgHom ℝ (RealMeromorphicGerm u) (AlgebraicGermField u)

noncomputable def optimizerInput (u : ℝ) : AlgebraicGermField u :=
  optimizerAmbientMap u (realParameterGerm u)

theorem optimizerInput_transcendental_real (u : ℝ) : Transcendental ℝ (optimizerInput u) :=
  fun h => realParameterGerm_transcendental u
    ((isAlgebraic_algHom_iff (optimizerAmbientMap u) (optimizerAmbientMap u).injective).mp h)

noncomputable def optimizerInputRationalEval (u : ℝ) :
    RatFunc ℝ →ₐ[ℝ] AlgebraicGermField u :=
  evalTranscendentalRatFunc (optimizerInput u) (optimizerInput_transcendental_real u)

noncomputable instance optimizerInputRationalAlgebra (u : ℝ) :
    Algebra (RatFunc ℝ) (AlgebraicGermField u) :=
  (optimizerInputRationalEval u).toRingHom.toAlgebra

instance (u : ℝ) : IsScalarTower ℝ (RatFunc ℝ) (AlgebraicGermField u) :=
  IsScalarTower.of_algebraMap_eq fun c => ((optimizerInputRationalEval u).commutes c).symm

theorem optimizerInput_deriv (u : ℝ) : (optimizerInput u)′ = 1 := by
  change ((algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u)) (realParameterGerm u))′ = 1
  rw [DifferentialAlgebra.deriv_algebraMap,realParameterGerm_deriv,map_one]

noncomputable instance optimizerRationalDifferential : Differential (RatFunc ℝ) := ⟨rationalParamDerivation ℝ⟩

instance (u : ℝ) : DifferentialAlgebra (RatFunc ℝ) (AlgebraicGermField u) :=
  ⟨evalTranscendentalRatFunc_derivative (optimizerInput_transcendental_real u)
    (optimizerInput_deriv u) (algebraicGerm_real_constant_deriv u)⟩

theorem optimizerComplex_const_algebraic_over_rational (u : ℝ) (c : ℂ) :
    IsAlgebraic (RatFunc ℝ) (algebraMap ℂ (AlgebraicGermField u) c) := by
  have h : IsAlgebraic ℝ (algebraMap ℂ (AlgebraicGermField u) c) :=
    (IsAlgebraic.of_finite ℝ c).algHom (complexConstantGermEmbedding u)
  exact h.extendScalars (algebraMap ℝ (RatFunc ℝ)).injective

/-- The base is the algebraic closure of the actual rational input field,
viewed as a complex intermediate field of the actual ambient field. -/
noncomputable def optimizerInputClosure (u : ℝ) : IntermediateField ℂ (AlgebraicGermField u) :=
  (algebraicClosure (RatFunc ℝ) (AlgebraicGermField u)).toSubfield.toIntermediateField
    (fun c => mem_algebraicClosure_iff.mpr (optimizerComplex_const_algebraic_over_rational u c))

theorem optimizerInputClosure_mem_iff (u : ℝ) (w : AlgebraicGermField u) :
    w ∈ optimizerInputClosure u ↔ IsAlgebraic (RatFunc ℝ) w := mem_algebraicClosure_iff

instance (u : ℝ) : IsAlgClosed (optimizerInputClosure u) :=
  IsAlgClosure.isAlgClosed (RatFunc ℝ) (K := algebraicClosure (RatFunc ℝ) (AlgebraicGermField u))

theorem optimizerInput_mem_closure (u : ℝ) : optimizerInput u ∈ optimizerInputClosure u := by
  apply (optimizerInputClosure_mem_iff u _).mpr
  have he : algebraMap (RatFunc ℝ) (AlgebraicGermField u) RatFunc.X = optimizerInput u :=
    evalTranscendentalRatFunc_X _ _
  rw [← he]
  exact isAlgebraic_algebraMap _

theorem isAlgebraic_deriv {B E : Type*} [Field B] [CharZero B] [Field E] [Algebra B E]
    [Differential B] [Differential E] [DifferentialAlgebra B E] {w : E} (hw : IsAlgebraic B w) :
    IsAlgebraic B w′ := by
  let L := IntermediateField.adjoin B ({w} : Set E)
  let y : L := ⟨w,IntermediateField.subset_adjoin B _ (Set.mem_singleton _)⟩
  letI : FiniteDimensional B L := IntermediateField.adjoin.finiteDimensional hw.isIntegral
  letI : Differential L := differentialFiniteDimensional B L
  letI : DifferentialAlgebra B L := differentialAlgebraFiniteDimensional
  have h := algHom_deriv L.val L.val.injective y (Algebra.IsSeparable.isSeparable B y)
  change L.val y′ = w′ at h
  rw [← h]
  exact (IsAlgebraic.of_finite B y′).algHom L.val

theorem optimizerInputClosure_stable (u : ℝ) :
    DerivationStable Differential.deriv (optimizerInputClosure u) := by
  intro w hw
  apply (optimizerInputClosure_mem_iff u _).mpr
  exact isAlgebraic_deriv ((optimizerInputClosure_mem_iff u w).mp hw)

theorem repeatedOptimizer_coordinates_excluded_from_tower {u : ℝ}
    (hu : RepeatedParameter u) (hd : deriv repeatedOptimumY u ≠ 0)
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hT : ClosedLiouvillianReach Differential.deriv (optimizerInputClosure u) G) :
    ¬ (optimizerAmbientMap u (repeatedMeromorphicX hu) ∈ G ∧
      optimizerAmbientMap u (repeatedMeromorphicS hu) ∈ G) := by
  obtain ⟨hx,hcon,hsq,hlog⟩ := algebraicGerm_optimizer_branch hu
  have hBase : ¬ (optimizerAmbientMap u (repeatedMeromorphicX hu) ∈ optimizerInputClosure u ∧
      optimizerAmbientMap u (repeatedMeromorphicS hu) ∈ optimizerInputClosure u) := by
    rintro ⟨hx',hs'⟩
    exact repeatedMeromorphic_XS_not_both_algebraic_in_closure hu hd
      ⟨(optimizerInputClosure_mem_iff u _).mp hx',(optimizerInputClosure_mem_iff u _).mp hs'⟩
  exact closed_liouvillian_tower_excludes_cover_coords Differential.deriv hT
    (algebraicGerm_parameter_transcendental u) (optimizerInput_mem_closure u)
    hx hcon hsq hlog (fun _ ha => algebraicGerm_only_complex_constants u ha) hBase

/-- The actual envelope slope B from equation (6) is not an element of
any finite elementary/antiderivative tower from the rational input. -/
theorem repeatedOptimizer_slope_excluded_from_tower {u : ℝ}
    (hu : RepeatedParameter u) (hd : deriv repeatedOptimumY u ≠ 0)
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hT : ClosedLiouvillianReach Differential.deriv (optimizerInputClosure u) G) :
    optimizerAmbientMap u (repeatedMeromorphicB hu) ∉ G := by
  intro hb
  letI : IsAlgClosed G := hT.closed
  letI : CharZero G := charZero_of_injective_algebraMap (algebraMap ℂ G).injective
  let E := AlgebraicGermField u
  let j := optimizerAmbientMap u
  let b : G := ⟨j (repeatedMeromorphicB hu),hb⟩
  let t : G := ⟨optimizerInput u,hT.le (optimizerInput_mem_closure u)⟩
  let x : E := j (repeatedMeromorphicX hu)
  let s : E := j (repeatedMeromorphicS hu)
  have equip : (algebraMap G E t) = optimizerInput u := rfl
  have eqb : (algebraMap G E b) = j (repeatedMeromorphicB hu) := rfl
  have hp : (1/4 : G) ≠ 0 := by norm_num
  have hp1 : 1+(1/4 : G) ≠ 0 := by norm_num
  obtain ⟨_,hcon,_,_⟩ := algebraicGerm_optimizer_branch hu
  have hC : (1+algebraMap G E (1/4))*s^2 - algebraMap G E t*(1+x)*s +
        (1+algebraMap G E (1/4)-algebraMap G E (1/2))*x^2+
          (1-algebraMap G E (1/2))*x-algebraMap G E (1/4)=0 := by
    simp only [map_div₀,map_one,map_ofNat,equip]
    change (1+1/4)*s^2 - optimizerInput u*(1+x)*s+(1+1/4-1/2)*x^2+
      (1-1/2)*x-1/4=0
    change (5/4)*s^2-optimizerInput u*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 = 0 at hcon
    linear_combination hcon
  have hB : algebraMap G E b*x*(1+x)*(algebraMap G E (1/2)*s-algebraMap G E t*x) =
      s^2*(x-algebraMap G E (1/4)) := by
    have h := congrArg j (repeatedMeromorphicB_mul hu)
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_div₀,map_ofNat,eqb,equip,
      AlgHom.commutes] at h ⊢
    exact h
  have hX : IsAlgebraic G x := repeatedB_algebraic_x hp hp1 hC hB
  have hS : IsAlgebraic G s := repeatedConic_algebraic_s hp1 hX hC
  exact repeatedOptimizer_coordinates_excluded_from_tower hu hd hT
    ⟨mem_intermediate_of_isAlgebraic G hX,mem_intermediate_of_isAlgebraic G hS⟩

end Vienna08
