module
public import Vienna08.RepeatedCoverFunctionField
public import Vienna08.RepeatedConicBranches
public import Vienna08.RepeatedGermTranscendence

@[expose] public section

open HahnSeries
open scoped LaurentSeries RatFunc Differential

namespace Vienna08

variable {F : Type*} [Field F] [CharZero F]
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

noncomputable def laurentChartDerivation (F : Type*) [Field F] [CharZero F] :
    Derivation ℤ F⸨X⸩ F⸨X⸩ := by
  let f : F⸨X⸩ →+ F⸨X⸩ := (LaurentSeries.derivative F).toAddMonoidHom
  refine Derivation.mk' (D := f.toIntLinearMap) ?_
  intro a b
  change LaurentSeries.derivative F (a*b) =
    a * LaurentSeries.derivative F b + b * LaurentSeries.derivative F a
  exact laurentDerivative_mul a b

theorem laurentChartDerivation_C (c : F) :
    laurentChartDerivation F (HahnSeries.C c) = 0 := by
  change LaurentSeries.derivative F (HahnSeries.C c) = 0
  ext n
  rw [laurent_derivative_coeff]
  by_cases h : n+1=0
  · rw [h,Int.cast_zero,zero_mul,HahnSeries.coeff_zero]
  · simp [HahnSeries.C_apply,coeff_single_of_ne h]

theorem laurent_order_one_transcendental {x : F⸨X⸩} (hx : x.order = 1) :
    Transcendental F x := by
  letI : Differential F⸨X⸩ := ⟨laurentChartDerivation F⟩
  apply transcendental_of_nonzero_const_deriv
  · change LaurentSeries.derivative F x ≠ 0
    intro he
    have hh := congrArg (fun y : F⸨X⸩ => y.coeff 0) he
    rw [laurent_derivative_coeff,HahnSeries.coeff_zero] at hh
    norm_num at hh
    have hn : x ≠ 0 := by intro h; rw [h,order_zero] at hx; omega
    exact hn (coeff_order_eq_zero.mp (hx.symm ▸ hh))
  · intro c
    rw [laurent_algebraMap_C]
    exact laurentChartDerivation_C c

theorem repeatedCover_laurent_chart {u : F} {x s : F⸨X⸩}
    (hx : x.order = 1)
    (h : (5/4)*s^2-(algebraMap F F⸨X⸩ u)*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 = 0) :
    let t := s/(1+x)
    let d := repeatedCoverD (algebraMap F F⸨X⸩ u) t
    Transcendental F t ∧ x = 1/d-1 ∧ s = t/d := by
  have hxT := laurent_order_one_transcendental hx
  have hx1 : 1+x ≠ 0 := by
    intro h0
    apply hxT
    rw [show x = -1 by linear_combination h0]
    exact isAlgebraic_one.neg
  letI : CharZero F⸨X⸩ := charZero_of_injective_algebraMap (algebraMap F F⸨X⸩).injective
  obtain ⟨hd,hx',hs'⟩ := repeatedConic_chart_coordinates hx1 h
  let j := algebraMap F F⸨X⸩
  let t := s/(1+x)
  refine ⟨?_,hx',hs'⟩
  intro ht
  apply hxT
  rw [hx']
  have hc (c : F) : IsAlgebraic F (j c) := isAlgebraic_algebraMap c
  have ha : IsAlgebraic F (repeatedCoverD (j u) t) := by
    unfold repeatedCoverD
    have he (a b : F) : j (a/b) = j a/j b := map_div₀ _ _ _
    rw [← show j (3/4) = 3/4 by rw [he]; simp only [j,map_ofNat], ← show j (5/4) = 5/4 by rw [he]; simp only [j,map_ofNat]]
    exact ((hc (3/4)).add ((hc (5/4)).mul (ht.pow 2))).sub ((hc u).mul ht)
  rw [one_div]
  exact ha.inv.sub isAlgebraic_one

theorem repeatedConic_coefficients_normalized {E : Type*} [Field E] [CharZero E]
    {x s u : E}
    (h : (1+1/4)*s^2-u*(1+x)*s+(1+1/4-1/2)*x^2+(1-1/2)*x-1/4=0) :
    (5/4)*s^2-u*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 = 0 := by
  linear_combination h

theorem repeatedCover_two_pole_evaluations {K : Type*} [Field K] [CharZero K]
    [Algebra K F] {u s₀ : F} (hu : Transcendental K u)
    (h : (5/4)*s₀^2-u*s₀-1/4 = 0)
    [Fact (Irreducible (repeatedCoverPolynomial u))] :
    ∃ e₁ e₂ : RepeatedCoverFunctionField u →ₐ[F] F⸨X⸩,
      (e₁ (repeatedCoverZ u)).order = -1 ∧
      (e₂ (repeatedCoverZ u)).order = -1 ∧
      Transcendental K ((e₁ (repeatedCoverY u)).coeff 0 / (e₂ (repeatedCoverY u)).coeff 0) := by
  letI : CharZero F⸨X⸩ := charZero_of_injective_algebraMap (algebraMap F F⸨X⸩).injective
  have hp0 : (1/4 : K) ≠ 0 := by norm_num
  have hpmap : algebraMap K F (1/4) = (1/4 : F) := by simp only [map_div₀,map_one,map_ofNat]
  have hp : 1+algebraMap K F (1/4) ≠ 0 := by rw [hpmap]; norm_num
  have hv : 1+2*algebraMap K F (1/4)-(1/2 : F) ≠ 0 := by rw [hpmap]; norm_num
  have hS : (1+algebraMap K F (1/4))*s₀^2-u*s₀-algebraMap K F (1/4) = 0 := by
    rw [hpmap]; linear_combination h
  obtain ⟨x,s,H,r₁,r₂,hx,hr₁,hr₂,_,_,hz₁,hz₂,hcon,hH,hratio⟩ :=
    repeatedConic_two_local_poles hp0 (v := 1/2) (by norm_num) hp hv hu hS
  let j := algebraMap F F⸨X⸩
  have hnum (n : ℕ) : j (n : F) = (n : F⸨X⸩) := map_natCast _ _
  have h4 : j (1/4 : F) = 1/4 := by rw [map_div₀,map_one]; exact congrArg ((1 : F⸨X⸩) / ·) (hnum 4)
  have h2 : j (1/2 : F) = 1/2 := by rw [map_div₀,map_one]; exact congrArg ((1 : F⸨X⸩) / ·) (hnum 2)
  have hh : (5/4)*s^2-j u*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 = 0 := by
    rw [hpmap,← laurent_algebraMap_C,← laurent_algebraMap_C,← laurent_algebraMap_C] at hcon
    change (1+j (1/4))*s^2-j u*(1+x)*s+(1+j (1/4)-j (1/2))*x^2+
      (1-j (1/2))*x-j (1/4)=0 at hcon
    rw [h4,h2] at hcon
    exact repeatedConic_coefficients_normalized hcon
  let t := s/(1+x)
  let d := repeatedCoverD (j u) t
  obtain ⟨ht,hxt,hst⟩ := repeatedCover_laurent_chart hx hh
  have hR (r : F⸨X⸩) (hR' : r^2 = x^2+s^2) :
      r^2 = (1/d-1)^2+(t/d)^2 := by
    rw [← hxt,← hst]
    exact hR'
  let f (r : F⸨X⸩) (hR' : r^2 = x^2+s^2) := repeatedCover_eval u ht r (hR r hR')
  have hY (r : F⸨X⸩) (hR' : r^2 = x^2+s^2) :
      f r hR' (repeatedCoverY u) = (1+r)/(1-r) := by
    dsimp only [f,repeatedCoverY,repeatedCoverR]
    simp only [map_div₀,map_add,map_sub,map_one,repeatedCover_eval_root]
  have hZ (r : F⸨X⸩) (hR' : r^2 = x^2+s^2) :
      f r hR' (repeatedCoverZ u) = HahnSeries.C (2:F)*r*H := by
    have hxs := repeatedCover_eval_XS u ht r (hR r hR')
    dsimp only [f,repeatedCoverZ,repeatedCoverR]
    simp only [map_mul,map_div₀,map_add,map_sub,map_one,repeatedCover_eval_root,
      repeatedCover_eval_base,AlgHom.commutes,hxs.1,hxs.2,← hxt,← hst]
    rw [hH,hpmap]
    simp only [laurent_algebraMap_C]
    rw [← laurent_algebraMap_C (1/4 : F),← laurent_algebraMap_C (1/2 : F)]
    simp only [map_div₀,map_one,laurent_algebraMap_C]
  refine ⟨f r₁ hr₁,f r₂ hr₂,?_,?_,?_⟩
  · rwa [hZ]
  · rwa [hZ]
  · rwa [hY,hY]

theorem laurent_order_ne_zero_transcendental {x : F⸨X⸩} (hx : x.order ≠ 0) :
    Transcendental F x := by
  letI : Differential F⸨X⸩ := ⟨laurentChartDerivation F⟩
  apply transcendental_of_nonzero_const_deriv
  · change LaurentSeries.derivative F x ≠ 0
    intro he
    have hh := congrArg (fun y : F⸨X⸩ => y.coeff (x.order-1)) he
    rw [laurent_derivative_coeff,sub_add_cancel,HahnSeries.coeff_zero] at hh
    have hn : x ≠ 0 := fun h => hx (h.symm ▸ order_zero)
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hx)
      (fun h => hn (coeff_order_eq_zero.mp h))) hh
  · intro c
    rw [laurent_algebraMap_C]
    exact laurentChartDerivation_C c

theorem repeatedCover_polePoint_exists [IsAlgClosed F] (u : F) :
    ∃ s : F, (5/4)*s^2-u*s-1/4 = 0 := by
  have hA : (5/4 : F) ≠ 0 := by norm_num
  have hs : ∃ s : F, discrim (5/4) (-u) (-1/4) = s*s := by
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (5/4) (-u) (-1/4)) (n := 2) (by decide)
    exact ⟨s,by simpa only [pow_two] using hs.symm⟩
  obtain ⟨t,ht⟩ := exists_quadratic_eq_zero hA hs
  refine ⟨t,?_⟩
  linear_combination ht

theorem repeatedCover_coordinates_transcendental [IsAlgClosed F] {K : Type*} [Field K]
    [CharZero K] [Algebra K F] {u : F} (hu : Transcendental K u)
    [Fact (Irreducible (repeatedCoverPolynomial u))] :
    Transcendental F (repeatedCoverY u) ∧ Transcendental F (repeatedCoverZ u) := by
  obtain ⟨s₀,hs⟩ := repeatedCover_polePoint_exists u
  obtain ⟨e₁,e₂,hz₁,hz₂,hy⟩ := repeatedCover_two_pole_evaluations hu hs
  constructor
  · intro hA
    let L := IntermediateField.adjoin F ({repeatedCoverY u} : Set (RepeatedCoverFunctionField u))
    letI : Algebra.IsAlgebraic F L := IntermediateField.isAlgebraic_adjoin_simple hA.isIntegral
    have hL : L = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L
    have hM : repeatedCoverY u ∈ (⊥ : IntermediateField F (RepeatedCoverFunctionField u)) := by
      rw [← hL]
      exact IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
    obtain ⟨c,hc⟩ := hM
    change algebraMap F (RepeatedCoverFunctionField u) c = repeatedCoverY u at hc
    have he₁ : e₁ (repeatedCoverY u) = algebraMap F F⸨X⸩ c := by rw [← hc,e₁.commutes]
    have he₂ : e₂ (repeatedCoverY u) = algebraMap F F⸨X⸩ c := by rw [← hc,e₂.commutes]
    apply hy
    rw [he₁,he₂,laurent_algebraMap_C]
    by_cases h0 : (HahnSeries.C c : F⸨X⸩).coeff 0 = 0
    · rw [h0,zero_div]
      exact isAlgebraic_zero
    · rw [div_self h0]
      exact isAlgebraic_one
  · intro hA
    have hz : (e₁ (repeatedCoverZ u)).order ≠ 0 := by rw [hz₁]; decide
    exact laurent_order_ne_zero_transcendental hz (hA.algHom e₁)

end Vienna08
