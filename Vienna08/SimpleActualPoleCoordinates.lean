module
public import Vienna08.SimplePoleEmbedding
public import Vienna08.SimpleSlopeRational

@[expose] public section

open Polynomial
open scoped RatFunc LaurentSeries

namespace Vienna08

theorem simpleCurveLog_exact_scaled_radius {F : Type*} [Field F] [CharZero F]
    {u R x s r : F} (hR : 1+R ≠ 0) (hx : x ≠ 0)
    (hv : (1/2)*s-u*x ≠ 0) :
    simpleCurveLog u (R/(1+R)) (x/(1+R)) (s/(1+R)) r =
      2*r*s*(R-1/4)/(x*(1+R)*((1/2)*s-u*x)) := by
  have h' : (1/2)*(s/(1+R))-u*(x/(1+R)) ≠ 0 := by
    rw [show (1/2)*(s/(1+R))-u*(x/(1+R))=((1/2)*s-u*x)/(1+R) by ring]
    exact div_ne_zero hv hR
  unfold simpleCurveLog
  field_simp
  ring

section Actual

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]

theorem simpleChart_actual_transcendental {u : F} {t b r : E}
    (hb : (5/4)*b^2-(algebraMap F E u)*b+simpleHypConstant t=0)
    (hr : r^2=(simpleHypW t^2+b^2)/(1-simpleHypZ t)^2)
    (hrt : Transcendental F r) : Transcendental F t := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let j := algebraMap F E
  have hc (a : F) : IsAlgebraic F (j a) := isAlgebraic_algebraMap a
  have hq (a b : ℕ) : IsAlgebraic F ((a:E)/b) :=
    by rw [div_eq_mul_inv]; exact (isAlgebraic_natCast a).mul (isAlgebraic_natCast b).inv
  intro ht
  have hzt : IsAlgebraic F (simpleHypZ t) := by
    unfold simpleHypZ
    rw [div_eq_mul_inv,show ((1/10:E)^2/t) = (1/10)^2*t⁻¹ from div_eq_mul_inv _ _]
    simpa only [Nat.cast_one,Nat.cast_ofNat] using ((ht.add (((hq 1 10).pow 2).mul ht.inv)).mul (isAlgebraic_natCast 2).inv)
  have hwt : IsAlgebraic F (simpleHypW t) := by
    unfold simpleHypW
    rw [div_eq_mul_inv,show ((1/10:E)^2/t) = (1/10)^2*t⁻¹ from div_eq_mul_inv _ _]
    simpa only [Nat.cast_one,Nat.cast_ofNat] using ((ht.sub (((hq 1 10).pow 2).mul ht.inv)).mul (isAlgebraic_natCast 2).inv)
  have ha : IsAlgebraic F (simpleHypConstant t) := by
    unfold simpleHypConstant
    simpa only [Nat.cast_one,Nat.cast_ofNat] using (((((hq 3 2).mul hzt).sub ((hq 1 2).mul hwt)).sub (hq 1 4)).sub ((hq 5 4).mul ((hq 1 10).pow 2)))
  have hbr : ((5/2)*b-j u)^2=(j u)^2-5*simpleHypConstant t := by
    linear_combination 5*hb
  have hbt : IsAlgebraic F ((5/2)*b-j u) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [hbr]
    exact ((hc u).pow 2).sub ((isAlgebraic_natCast 5).mul ha)
  have hbA : IsAlgebraic F b := by
    have he : b=((2/5):E)*(((5/2)*b-j u)+j u) := by ring
    rw [he]
    simpa only [Nat.cast_one,Nat.cast_ofNat] using ((hq 2 5).mul (hbt.add (hc u)))
  apply hrt
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [hr,div_eq_mul_inv]
  exact ((hwt.pow 2).add (hbA.pow 2)).mul ((isAlgebraic_one.sub hzt).pow 2).inv

theorem simpleActual_eval_YZ_of_chart {u : F}
    [Fact (Irreducible (simpleFirstPolynomial u))]
    [Fact (Irreducible (simpleSecondPolynomial u))]
    {t b r : E}
    (hb : (5/4)*b^2-(algebraMap F E u)*b+simpleHypConstant t=0)
    (hr : r^2=(simpleHypW t^2+b^2)/(1-simpleHypZ t)^2)
    (htt : Transcendental F t) :
    ∃ e : AdjoinRoot (simpleSecondPolynomial u) →ₐ[F] E,
      e (AdjoinRoot.root (simpleSecondPolynomial u)) = r ∧
      e (simpleDoublePoleY u) = simpleCurveLogArg r ∧
      e (simpleDoublePoleLog u) =
        simpleCurveLog (algebraMap F E u) (simpleHypZ t) (simpleHypW t) b r := by
  let v := evalTranscendentalRatFunc t htt
  have hvX : v.toRingHom RatFunc.X = t := evalTranscendentalRatFunc_X _ _
  have hvu : v.toRingHom (algebraMap F (RatFunc F) u) = algebraMap F E u := v.commutes u
  have hz : v.toRingHom (simpleHypZ RatFunc.X) = simpleHypZ t := by
    simp only [simpleHypZ,map_div₀,map_add,map_pow,map_ofNat,map_one,hvX]
  have hw : v.toRingHom (simpleHypW RatFunc.X) = simpleHypW t := by
    simp only [simpleHypW,map_div₀,map_sub,map_pow,map_ofNat,map_one,hvX]
  have hf : (simpleFirstPolynomial u).eval₂ v.toRingHom b = 0 := by
    rw [simpleFirstPolynomial,eval₂_add,eval₂_add,eval₂_mul,eval₂_mul,eval₂_pow,
      eval₂_X,eval₂_C,eval₂_C,eval₂_C]
    simp only [map_div₀,map_ofNat,map_neg,map_sub,map_add,map_mul,map_pow,map_one,hvu,
      simpleHypConstant,hz,hw]
    simpa only [simpleHypConstant,neg_mul,sub_eq_add_neg] using hb
  let e := AdjoinRoot.liftAlgHom (simpleFirstPolynomial u) v b hf
  have hEZ : e (simpleFZ u) = simpleHypZ t := by
    exact (AdjoinRoot.lift_of hf).trans hz
  have hEW : e (simpleFW u) = simpleHypW t := by
    exact (AdjoinRoot.lift_of hf).trans hw
  have hEB : e (simpleFB u) = b := by
    exact AdjoinRoot.lift_root hf
  have hEU : e (simpleFU u) = algebraMap F E u := by
    exact (AdjoinRoot.lift_of hf).trans hvu
  have hg : (simpleSecondPolynomial u).eval₂ e.toRingHom r = 0 := by
    have ez : e.toRingHom (simpleFZ u) = simpleHypZ t := hEZ
    have ew : e.toRingHom (simpleFW u) = simpleHypW t := hEW
    have eb : e.toRingHom (simpleFB u) = b := hEB
    simpa only [simpleSecondPolynomial,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,
      map_div₀,map_add,map_pow,map_sub,map_one,sub_eq_zero,ez,ew,eb] using hr
  let l := AdjoinRoot.liftAlgHom (simpleSecondPolynomial u) e r hg
  have hlx (q : AdjoinRoot (simpleFirstPolynomial u)) : l (AdjoinRoot.of _ q) = e q := by
    exact AdjoinRoot.lift_of hg
  have hlr : l (AdjoinRoot.root _) = r := AdjoinRoot.lift_root hg
  refine ⟨l,hlr,?_,?_⟩
  · simp only [simpleDoublePoleY,simpleCurveLogArg,map_div₀,map_add,map_sub,map_one,hlr]
  · simp only [simpleDoublePoleLog,simpleCurveLog,map_div₀,map_mul,map_sub,map_ofNat,
      map_one,hlx,hlr,hEZ,hEW,hEB,hEU]

theorem simpleChart_r_transcendental_of_chart [IsAlgClosed F]
    {K : Type*} [Field K] [CharZero K] [Algebra K F] {u : F}
    (hu : Transcendental K u) {t b r : E}
    (hb : (5/4)*b^2-(algebraMap F E u)*b+simpleHypConstant t=0)
    (hr : r^2=(simpleHypW t^2+b^2)/(1-simpleHypZ t)^2)
    (htt : Transcendental F t) :
    Transcendental F r := by
  letI : Fact (Irreducible (simpleFirstPolynomial u)) := ⟨simpleFirstPolynomial_irreducible u⟩
  letI : Fact (Irreducible (simpleSecondPolynomial u)) := ⟨simple_secondCover_irreducible hu⟩
  let G := AdjoinRoot (simpleSecondPolynomial u)
  let p := AdjoinRoot.root (simpleSecondPolynomial u)
  let B := AdjoinRoot (simpleFirstPolynomial u)
  obtain ⟨e,er,_,_⟩ := simpleActual_eval_YZ_of_chart hb hr htt
  intro h
  have hp : IsAlgebraic F p := by
    apply (isAlgebraic_algHom_iff e e.injective).mp
    rwa [show e p=r from er]
  let L := IntermediateField.adjoin F ({p} : Set G)
  letI : Algebra.IsAlgebraic F L := IntermediateField.isAlgebraic_adjoin_simple hp.isIntegral
  have hL : L = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L
  have hM : p ∈ (⊥ : IntermediateField F G) := by
    rw [← hL]
    exact IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  obtain ⟨c,hc⟩ := hM
  change algebraMap F G c = p at hc
  have heq := AdjoinRoot.eval₂_root (simpleSecondPolynomial u)
  change (simpleSecondPolynomial u).eval₂ (AdjoinRoot.of (simpleSecondPolynomial u)) p=0 at heq
  rw [← hc] at heq
  have hmap : algebraMap F G c = AdjoinRoot.of (simpleSecondPolynomial u) (algebraMap F B c) := by rfl
  rw [hmap,Polynomial.eval₂_at_apply, map_eq_zero (AdjoinRoot.of (simpleSecondPolynomial u))] at heq
  have hr' : (simpleSecondPolynomial u).IsRoot (algebraMap F B c) := heq
  have hdeg : (simpleSecondPolynomial u).natDegree = 2 := by
    unfold simpleSecondPolynomial
    exact natDegree_X_pow_sub_C
  exact (Fact.out : Irreducible (simpleSecondPolynomial u)).not_isRoot_of_natDegree_ne_one
    (by intro hh; rw [hdeg] at hh; omega) hr'

theorem simpleDouble_coordinates_transcendental [IsAlgClosed F]
    {K : Type*} [Field K] [CharZero K] [Algebra K F] {u : F}
    (hu : Transcendental K u) [Fact (Irreducible (simpleFirstPolynomial u))]
    [Fact (Irreducible (simpleSecondPolynomial u))] :
    Transcendental F (simpleDoublePoleY u) ∧ Transcendental F (simpleDoublePoleLog u) := by
  obtain ⟨e₁,e₂,hz₁,hz₂,hy₁,hy₂,hr⟩ := simplePole_double_evaluations hu
  constructor
  · intro hA
    let L := IntermediateField.adjoin F ({simpleDoublePoleY u} : Set (AdjoinRoot (simpleSecondPolynomial u)))
    letI : Algebra.IsAlgebraic F L := IntermediateField.isAlgebraic_adjoin_simple hA.isIntegral
    have hL : L = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L
    have hM : simpleDoublePoleY u ∈ (⊥ : IntermediateField F (AdjoinRoot (simpleSecondPolynomial u))) := by
      rw [← hL]
      exact IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
    obtain ⟨c,hc⟩ := hM
    change algebraMap F (AdjoinRoot (simpleSecondPolynomial u)) c = simpleDoublePoleY u at hc
    have he₁ : e₁ (simpleDoublePoleY u) = algebraMap F F⸨X⸩ c := by rw [← hc,e₁.commutes]
    have he₂ : e₂ (simpleDoublePoleY u) = algebraMap F F⸨X⸩ c := by rw [← hc,e₂.commutes]
    apply hr
    rw [he₁,he₂,laurent_algebraMap_C]
    by_cases h0 : (HahnSeries.C c : F⸨X⸩).coeff 0 = 0
    · rw [h0,zero_div]
      exact isAlgebraic_zero
    · rw [div_self h0]
      exact isAlgebraic_one
  · intro hA
    have hz : (e₁ (simpleDoublePoleLog u)).order ≠ 0 := by rw [hz₁]; decide
    exact laurent_order_ne_zero_transcendental hz (hA.algHom e₁)

theorem simpleActual_coordinates_transcendental [IsAlgClosed F]
    {K : Type*} [Field K] [CharZero K] [Algebra K F] {u : F}
    (hu : Transcendental K u) {t b r : E}
    (hb : (5/4)*b^2-(algebraMap F E u)*b+simpleHypConstant t=0)
    (hr : r^2=(simpleHypW t^2+b^2)/(1-simpleHypZ t)^2)
    (hrt : Transcendental F r) :
    Transcendental F (simpleCurveLogArg r) ∧
      Transcendental F (simpleCurveLog (algebraMap F E u) (simpleHypZ t) (simpleHypW t) b r) := by
  letI : Fact (Irreducible (simpleFirstPolynomial u)) := ⟨simpleFirstPolynomial_irreducible u⟩
  letI : Fact (Irreducible (simpleSecondPolynomial u)) := ⟨simple_secondCover_irreducible hu⟩
  obtain ⟨e,_,hy,hz⟩ := simpleActual_eval_YZ_of_chart hb hr
    (simpleChart_actual_transcendental hb hr hrt)
  obtain ⟨hY,hZ⟩ := simpleDouble_coordinates_transcendental hu
  constructor
  · rw [← hy]; intro hA; exact hY ((isAlgebraic_algHom_iff e e.injective).mp hA)
  · rw [← hz]; intro hA; exact hZ ((isAlgebraic_algHom_iff e e.injective).mp hA)

end Actual

end Vienna08
