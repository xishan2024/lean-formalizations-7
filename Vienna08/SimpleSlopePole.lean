module
public import Vienna08.SimpleTowerAmbient

@[expose] public section

open Polynomial HahnSeries
open scoped LaurentSeries PowerSeries RatFunc Differential

namespace Vienna08
set_option maxHeartbeats 1700000

noncomputable def simpleCurveSlope {E : Type*} [Field E] (u z w b : E) : E :=
  b^2*((5/4)*z-1/4)/(w*((1/2)*b-u*w))

section Laurent
variable {F : Type*} [Field F] [CharZero F]

theorem simplePole_slope_order {u s : F} {B : F⟦X⟧}
    (hs : s ≠ 0) (hb : PowerSeries.constantCoeff B = (9/10)*s) :
    let z : F⸨X⸩ := simplePole_Z F
    let w : F⸨X⸩ := simplePole_W F
    let b : F⸨X⸩ := B
    (simpleCurveSlope (algebraMap F F⸨X⸩ u) z w b).order = -1 := by
  let j : F⟦X⟧ →+* F⸨X⸩ := ofPowerSeries ℤ F
  let jF := algebraMap F F⸨X⸩
  have hJC (a : F) : j (PowerSeries.C a) = jF a :=
    (ofPowerSeries_C a).trans (laurent_algebraMap_C a).symm
  let M := B^2*(PowerSeries.C (5/4:F)*simplePole_Z F-PowerSeries.C (1/4:F))
  let D := PowerSeries.C (1/2:F)*B-PowerSeries.C u*simplePole_W F
  have hm : PowerSeries.constantCoeff M ≠ 0 := by
    simp only [M,map_mul,map_sub,map_pow,PowerSeries.constantCoeff_C,hb,simplePole_Z_center]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) hs)) ?_
    norm_num
  have hd : PowerSeries.constantCoeff D ≠ 0 := by
    simp only [D,map_mul,map_sub,PowerSeries.constantCoeff_C,hb,simplePole_W_center,mul_zero,sub_zero]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hs)
  have hW := laurent_order_one_of_powerSeries (simplePole_W_center (F:=F))
    (by rw [simplePole_W_first]; exact one_ne_zero)
  have hD := laurent_order_zero_of_powerSeries hd
  have hM := laurent_order_zero_of_powerSeries hm
  change (j (simplePole_W F)).order = 1 at hW
  change (j D).order = 0 at hD
  change (j M).order = 0 at hM
  have hWn : j (simplePole_W F) ≠ 0 := by intro he; rw [he,order_zero] at hW; omega
  have hnon {P : F⟦X⟧} (hp : PowerSeries.constantCoeff P ≠ 0) : j P ≠ 0 := by
    intro hz
    exact hp (by rw [show P=0 from ofPowerSeries_injective (show j P=j 0 by rwa [map_zero])]; simp)
  have hDn : j D ≠ 0 := hnon hd
  have hMn : j M ≠ 0 := hnon hm
  change (simpleCurveSlope (jF u) (j (simplePole_Z F)) (j (simplePole_W F)) (j B)).order = -1
  have he : simpleCurveSlope (jF u) (j (simplePole_Z F)) (j (simplePole_W F)) (j B) =
      j M/(j (simplePole_W F)*j D) := by
    simp only [M,D,simpleCurveSlope,map_mul,map_pow,map_sub,hJC,map_div₀,map_ofNat,map_one]
  rw [he]
  let d := j (simplePole_W F)*j D
  have hdn : d ≠ 0 := mul_ne_zero hWn hDn
  have hdo : d.order=1 := by rw [show d=j (simplePole_W F)*j D from rfl,order_mul hWn hDn,hW,hD,add_zero]
  have h' := congrArg HahnSeries.order (div_mul_cancel₀ (j M) hdn)
  rw [order_mul (div_ne_zero hMn hdn) hdn,hdo,hM] at h'
  change (j M/d).order = -1
  omega

noncomputable def simpleFirstSlope (u : F) [Fact (Irreducible (simpleFirstPolynomial u))] :
    AdjoinRoot (simpleFirstPolynomial u) :=
  simpleCurveSlope (simpleFU u) (simpleFZ u) (simpleFW u) (simpleFB u)

theorem simpleFirstSlope_transcendental [IsAlgClosed F] {K : Type*} [Field K] [CharZero K]
    [Algebra K F] {u : F} (hu : Transcendental K u)
    [Fact (Irreducible (simpleFirstPolynomial u))] :
    Transcendental F (simpleFirstSlope u) := by
  obtain ⟨s,B,R,hs0,_,_,_,hB,hfb,_,_⟩ := simplePole_series_lifts hu
  obtain ⟨e,hz,hw,hc,hb⟩ := simplePole_first_embedding hfb
  let A : AdjoinRoot (simpleFirstPolynomial u) →ₐ[F] F⸨X⸩ :=
    ⟨e,fun c => hc c⟩
  have h : (A (simpleFirstSlope u)).order = -1 := by
    change (e (simpleFirstSlope u)).order = -1
    have hU : e (simpleFU u) = algebraMap F F⸨X⸩ u := hc u
    have hZ : e (simpleFZ u) = (simplePole_Z F : F⟦X⟧) := hz
    have hW : e (simpleFW u) = (simplePole_W F : F⟦X⟧) := hw
    have hB' : e (simpleFB u) = (B : F⸨X⸩) := hb
    have he : e (simpleFirstSlope u) =
        simpleCurveSlope (algebraMap F F⸨X⸩ u) (simplePole_Z F : F⟦X⟧)
          (simplePole_W F : F⟦X⟧) (B : F⸨X⸩) := by
      simp only [simpleFirstSlope,simpleCurveSlope,map_mul,map_pow,map_sub,map_ofNat,map_one,
        map_div₀,hZ,hW,hB',hU]
    rw [he]
    exact simplePole_slope_order (u := u) hs0 hB
  intro ha
  exact laurent_order_ne_zero_transcendental (by rw [h]; decide) (ha.algHom A)

end Laurent

section Actual

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]

theorem simpleActual_slope_transcendental [IsAlgClosed F] {K : Type*}
    [Field K] [CharZero K] [Algebra K F] {u : F} (hu : Transcendental K u)
    {t b : E} (htt : Transcendental F t)
    (hb : (5/4)*b^2-(algebraMap F E u)*b+simpleHypConstant t=0) :
    Transcendental F (simpleCurveSlope (algebraMap F E u) (simpleHypZ t) (simpleHypW t) b) := by
  letI : Fact (Irreducible (simpleFirstPolynomial u)) := ⟨simpleFirstPolynomial_irreducible u⟩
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
  have hEZ : e (simpleFZ u) = simpleHypZ t := (AdjoinRoot.lift_of hf).trans hz
  have hEW : e (simpleFW u) = simpleHypW t := (AdjoinRoot.lift_of hf).trans hw
  have hEB : e (simpleFB u) = b := AdjoinRoot.lift_root hf
  have hEU : e (simpleFU u) = algebraMap F E u := (AdjoinRoot.lift_of hf).trans hvu
  have he : e (simpleFirstSlope u) =
      simpleCurveSlope (algebraMap F E u) (simpleHypZ t) (simpleHypW t) b := by
    simp only [simpleFirstSlope,simpleCurveSlope,map_div₀,map_mul,map_sub,map_pow,map_ofNat,map_one,
      hEZ,hEW,hEB,hEU]
  intro h
  apply simpleFirstSlope_transcendental hu
  apply (isAlgebraic_algHom_iff e e.injective).mp
  rwa [he]

end Actual

end Vienna08

