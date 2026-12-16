module
public import Vienna08.SimplePoleSeries

@[expose] public section

open Polynomial HahnSeries
open scoped PowerSeries LaurentSeries RatFunc

namespace Vienna08

variable {F : Type*} [Field F] [CharZero F]

theorem simplePole_first_embedding {u : F} {B : F⟦X⟧}
    (hb : simpleSeriesQuadratic u (simplePole_A F) B = 0) :
    ∃ e : AdjoinRoot (simpleFirstPolynomial u) →+* F⸨X⸩,
      e (AdjoinRoot.of (simpleFirstPolynomial u) (simpleHypZ RatFunc.X)) = (simplePole_Z F : F⟦X⟧) ∧
      e (AdjoinRoot.of (simpleFirstPolynomial u) (simpleHypW RatFunc.X)) = (simplePole_W F : F⟦X⟧) ∧
      (∀ c : F, e (AdjoinRoot.of (simpleFirstPolynomial u) (algebraMap F (RatFunc F) c)) =
        algebraMap F F⸨X⸩ c) ∧
      e (AdjoinRoot.root (simpleFirstPolynomial u)) = B := by
  letI : CharZero F⸨X⸩ := charZero_of_injective_algebraMap (algebraMap F F⸨X⸩).injective
  let j : F⟦X⟧ →+* F⸨X⸩ := HahnSeries.ofPowerSeries ℤ F
  let J := algebraMap F F⸨X⸩
  let T := simplePole_T F
  have hJC (a : F) : j (PowerSeries.C a) = J a :=
    (HahnSeries.ofPowerSeries_C a).trans (laurent_algebraMap_C a).symm
  have hcenter : j T = single 1 1 + J (1/10) := by
    rw [show T=PowerSeries.C (1/10)+PowerSeries.X from rfl,map_add,hJC,
      HahnSeries.ofPowerSeries_X,add_comm]
  have hT : Transcendental F (j T) := by
    intro h
    apply laurent_single_one_transcendental (F := F)
    have h' := h.sub (isAlgebraic_algebraMap (A:=F⸨X⸩) (1/10:F))
    change IsAlgebraic F (j T-J (1/10)) at h'
    rwa [hcenter,add_sub_cancel_right] at h'
  have he : j T⁻¹ = (j T)⁻¹ := by
    have hn : j T ≠ 0 := by intro h; exact hT (h.symm ▸ isAlgebraic_zero)
    apply mul_left_cancel₀ hn
    rw [← map_mul,mul_inv_cancel₀ hn,PowerSeries.mul_inv_cancel T
      (by norm_num [T,simplePole_T_center]),map_one]
  have hZ : j (simplePole_Z F) = simpleHypZ (j T) := by
    simp only [simplePole_Z,simpleHypZ,map_mul,map_add,hJC,he,T,map_div₀,map_one,map_ofNat,map_pow]
    ring
  have hW : j (simplePole_W F) = simpleHypW (j T) := by
    simp only [simplePole_W,simpleHypW,map_mul,map_sub,hJC,he,T,map_div₀,map_one,map_ofNat,map_pow]
    ring
  have hA : j (simplePole_A F) = simpleHypConstant (j T) := by
    simp only [simplePole_A,simpleHypConstant,map_mul,map_add,map_sub,hJC,hZ,hW,map_div₀,map_one,
      map_ofNat,map_pow]
    ring
  let e := evalTranscendentalRatFunc (j T) hT
  have heX : e.toRingHom RatFunc.X = j T := evalTranscendentalRatFunc_X _ _
  have heu : e.toRingHom (algebraMap F (RatFunc F) u) = J u := e.commutes u
  have hq : (simpleFirstPolynomial u).eval₂ e.toRingHom (j B) = 0 := by
    rw [simpleFirstPolynomial,eval₂_add,eval₂_add,eval₂_mul,eval₂_mul,eval₂_pow,
      eval₂_X,eval₂_C,eval₂_C,eval₂_C]
    simp only [map_div₀,map_ofNat,map_neg,map_one,heu,simpleHypConstant,simpleHypZ,simpleHypW,
      map_mul,map_add,map_sub,map_pow,heX]
    have hh := congrArg j hb
    simpa only [simpleSeriesQuadratic,map_mul,map_add,map_sub,map_neg,map_pow,map_zero,hJC,hA,map_div₀,
      map_ofNat,neg_mul,sub_eq_add_neg,simpleHypConstant,simpleHypZ,simpleHypW] using hh
  let l := AdjoinRoot.lift e.toRingHom (j B) hq
  refine ⟨l,?_,?_,?_,AdjoinRoot.lift_root hq⟩
  · rw [show l (AdjoinRoot.of (simpleFirstPolynomial u) (simpleHypZ RatFunc.X)) =
      e.toRingHom (simpleHypZ RatFunc.X) from AdjoinRoot.lift_of hq]
    simpa only [simpleHypZ,map_div₀,map_add,map_pow,map_ofNat,map_one,heX] using hZ.symm
  · rw [show l (AdjoinRoot.of (simpleFirstPolynomial u) (simpleHypW RatFunc.X)) =
      e.toRingHom (simpleHypW RatFunc.X) from AdjoinRoot.lift_of hq]
    simpa only [simpleHypW,map_div₀,map_sub,map_pow,map_ofNat,map_one,heX] using hW.symm
  · intro c
    exact (AdjoinRoot.lift_of hq).trans (e.commutes c)

section Double

variable (u : F) [Fact (Irreducible (simpleFirstPolynomial u))]

noncomputable abbrev simpleFZ : AdjoinRoot (simpleFirstPolynomial u) :=
  AdjoinRoot.of (simpleFirstPolynomial u) (simpleHypZ RatFunc.X)

noncomputable abbrev simpleFW : AdjoinRoot (simpleFirstPolynomial u) :=
  AdjoinRoot.of (simpleFirstPolynomial u) (simpleHypW RatFunc.X)

noncomputable abbrev simpleFB : AdjoinRoot (simpleFirstPolynomial u) :=
  AdjoinRoot.root (simpleFirstPolynomial u)

noncomputable abbrev simpleFU : AdjoinRoot (simpleFirstPolynomial u) :=
  AdjoinRoot.of (simpleFirstPolynomial u) (algebraMap F (RatFunc F) u)

noncomputable def simpleSecondPolynomial : (AdjoinRoot (simpleFirstPolynomial u))[X] :=
  X^2-Polynomial.C (((simpleFW u)^2+(simpleFB u)^2)/(1-simpleFZ u)^2)

noncomputable def simpleDoublePoleLog [Fact (Irreducible (simpleSecondPolynomial u))] :
    AdjoinRoot (simpleSecondPolynomial u) :=
  simpleCurveLog
    (AdjoinRoot.of (simpleSecondPolynomial u) (simpleFU u))
    (AdjoinRoot.of (simpleSecondPolynomial u) (simpleFZ u))
    (AdjoinRoot.of (simpleSecondPolynomial u) (simpleFW u))
    (AdjoinRoot.of (simpleSecondPolynomial u) (simpleFB u))
    (AdjoinRoot.root (simpleSecondPolynomial u))

noncomputable def simpleDoublePoleY [Fact (Irreducible (simpleSecondPolynomial u))] :
    AdjoinRoot (simpleSecondPolynomial u) :=
  simpleCurveLogArg (AdjoinRoot.root (simpleSecondPolynomial u))

theorem simplePole_second_lift
    (e : AdjoinRoot (simpleFirstPolynomial u) →+* F⸨X⸩) (r : F⸨X⸩)
    (hr : r^2 = ((e (simpleFW u))^2+(e (simpleFB u))^2)/(1-e (simpleFZ u))^2) :
    ∃ l : AdjoinRoot (simpleSecondPolynomial u) →+* F⸨X⸩,
      l.comp (AdjoinRoot.of (simpleSecondPolynomial u))=e ∧
      l (AdjoinRoot.root (simpleSecondPolynomial u))=r := by
  have h : (simpleSecondPolynomial u).eval₂ e r=0 := by
    simpa only [simpleSecondPolynomial,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,
      map_div₀,map_add,map_pow,map_sub,map_one,sub_eq_zero] using hr
  exact ⟨AdjoinRoot.lift e r h,AdjoinRoot.lift_comp_of h,AdjoinRoot.lift_root h⟩

end Double

variable {K : Type*} [Field K] [CharZero K] [Algebra K F]

theorem simplePole_double_evaluations [IsAlgClosed F] {u : F} (hu : Transcendental K u)
    [Fact (Irreducible (simpleFirstPolynomial u))]
    [Fact (Irreducible (simpleSecondPolynomial u))] :
    ∃ l₁ l₂ : AdjoinRoot (simpleSecondPolynomial u) →ₐ[F] F⸨X⸩,
      (l₁ (simpleDoublePoleLog u)).order = -1 ∧ (l₂ (simpleDoublePoleLog u)).order = -1 ∧
      (l₁ (simpleDoublePoleY u)).order = 0 ∧ (l₂ (simpleDoublePoleY u)).order = 0 ∧
      Transcendental K ((l₁ (simpleDoublePoleY u)).coeff 0 / (l₂ (simpleDoublePoleY u)).coeff 0) := by
  obtain ⟨s,B,R,hs0,hs1,hsm,hsT,hb,hFB,hr,hR⟩ := simplePole_series_lifts hu
  obtain ⟨e,hez,hew,heu,heb⟩ := simplePole_first_embedding hFB
  let j : F⟦X⟧ →+* F⸨X⸩ := HahnSeries.ofPowerSeries ℤ F
  have hD : PowerSeries.constantCoeff (1-simplePole_Z F) ≠ 0 := by
    norm_num [simplePole_Z_center]
  have hdn : j (1-simplePole_Z F) ≠ 0 := by
    intro hh
    exact hD (by rw [show (1-simplePole_Z F)=0 from HahnSeries.ofPowerSeries_injective
      (show j (1-simplePole_Z F)=j 0 by rwa [map_zero])]; simp)
  have hinv : j ((1-simplePole_Z F)⁻¹) = (j (1-simplePole_Z F))⁻¹ := by
    apply mul_left_cancel₀ hdn
    rw [mul_inv_cancel₀ hdn,← map_mul,PowerSeries.mul_inv_cancel _ hD,map_one]
  have h₁ : (j R)^2 = ((e (simpleFW u))^2+(e (simpleFB u))^2)/(1-e (simpleFZ u))^2 := by
    have h := congrArg j hR
    simp only [map_mul,map_add,map_sub,map_pow,map_one,hinv] at h
    rw [show e (simpleFW u)=j (simplePole_W F) from hew,
      show e (simpleFB u)=j B from heb,show e (simpleFZ u)=j (simplePole_Z F) from hez,
      div_eq_mul_inv,← inv_pow]
    exact h
  have h₂ : (j (-R))^2 = ((e (simpleFW u))^2+(e (simpleFB u))^2)/(1-e (simpleFZ u))^2 := by
    rwa [map_neg,neg_sq]
  obtain ⟨l₁,hle₁,hlr₁⟩ := simplePole_second_lift u e (j R) h₁
  obtain ⟨l₂,hle₂,hlr₂⟩ := simplePole_second_lift u e (j (-R)) h₂
  have hc₁ (x : AdjoinRoot (simpleFirstPolynomial u)) :
      l₁ (AdjoinRoot.of (simpleSecondPolynomial u) x) = e x := congrFun (congrArg DFunLike.coe hle₁) x
  have hc₂ (x : AdjoinRoot (simpleFirstPolynomial u)) :
      l₂ (AdjoinRoot.of (simpleSecondPolynomial u) x) = e x := congrFun (congrArg DFunLike.coe hle₂) x
  let L₁ : AdjoinRoot (simpleSecondPolynomial u) →ₐ[F] F⸨X⸩ :=
    ⟨l₁,fun c => (hc₁ _).trans (heu c)⟩
  let L₂ : AdjoinRoot (simpleSecondPolynomial u) →ₐ[F] F⸨X⸩ :=
    ⟨l₂,fun c => (hc₂ _).trans (heu c)⟩
  have hlo₁ : (l₁ (simpleDoublePoleLog u)).order = -1 := by
    simp only [simpleDoublePoleLog,simpleCurveLog,map_div₀,map_mul,map_sub,map_one,map_ofNat,
      hc₁,hlr₁,hez,hew,simpleFU,heu,heb]
    exact simplePole_log_order hs0 hb hr hs0
  have hlo₂ : (l₂ (simpleDoublePoleLog u)).order = -1 := by
    simp only [simpleDoublePoleLog,simpleCurveLog,map_div₀,map_mul,map_sub,map_one,map_ofNat,
      hc₂,hlr₂,hez,hew,simpleFU,heu,heb]
    exact simplePole_log_order hs0 hb (by simp [hr]) (neg_ne_zero.mpr hs0)
  have hy₁ : l₁ (simpleDoublePoleY u) = simpleCurveLogArg (j R) := by
    simp [simpleDoublePoleY,simpleCurveLogArg,hlr₁]
  have hy₂ : l₂ (simpleDoublePoleY u) = simpleCurveLogArg (j (-R)) := by
    simp [simpleDoublePoleY,simpleCurveLogArg,hlr₂]
  obtain ⟨hyo₁,hyc₁⟩ := simplePole_logArg_coeff hr hs1 hsm
  have hr₂ : PowerSeries.constantCoeff (-R)=-s := by simp [hr]
  have hns1 : -s ≠ 1 := by intro h; exact hsm (by linear_combination -h)
  have hnsm : -s ≠ -1 := fun h => hs1 (by exact neg_inj.mp h)
  obtain ⟨hyo₂,hyc₂⟩ := simplePole_logArg_coeff hr₂ hns1 hnsm
  refine ⟨L₁,L₂,hlo₁,hlo₂,hy₁.symm ▸ hyo₁,hy₂.symm ▸ hyo₂,?_⟩
  change Transcendental K ((l₁ (simpleDoublePoleY u)).coeff 0 / (l₂ (simpleDoublePoleY u)).coeff 0)
  rw [hy₁,hy₂]
  change Transcendental K ((simpleCurveLogArg (j R)).coeff 0 / (simpleCurveLogArg (j (-R))).coeff 0)
  rw [hyc₁,hyc₂]
  have he : simpleCurveLogArg s / simpleCurveLogArg (-s) = ((1+s)/(1-s))^2 := by
    unfold simpleCurveLogArg
    have hp : 1+s ≠ 0 := by intro h; exact hsm (by linear_combination h)
    have hm : 1-s ≠ 0 := sub_ne_zero.mpr hs1.symm
    rw [sub_neg_eq_add,← sub_eq_add_neg]
    field_simp [hp,hm]
  rwa [he]

end Vienna08
