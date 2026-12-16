module
public import Vienna08.SimpleSecondCover
public import Vienna08.SimplePoleResidueValue

@[expose] public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace Vienna08

variable {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]

theorem simplePole_graph_center {u s : F} (hu : Transcendental K u)
    (hs : (5/4)*s^2-u*(10/9)*s+(1/9-1/4)=0) :
    let b := (9/10 : F)*s
    (5/4)*b^2-u*b+simpleHypConstant (1/10) = 0 ∧
      (5/2)*b-u ≠ 0 := by
  dsimp only
  have hκ : simpleHypConstant (1/10:F) = -9/80 := by
    norm_num [simpleHypConstant,simpleHypZ,simpleHypW]
  have hb : (5/4)*((9/10:F)*s)^2-u*((9/10:F)*s)+simpleHypConstant (1/10) = 0 := by
    rw [hκ]
    linear_combination (81/100 : F)*hs
  refine ⟨hb,?_⟩
  intro he
  have he' : u^2 = -(9/16 : F) := by
    rw [hκ] at hb
    have h := sub_eq_zero.mp he
    rw [← h] at hb ⊢
    linear_combination -5*hb
  apply hu
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [he']
  simpa only [map_div₀,map_neg,map_ofNat] using (isAlgebraic_algebraMap (A:=F) (-(9/16):K))

noncomputable def simplePole_T (F : Type*) [Field F] : F⟦X⟧ :=
  PowerSeries.C (1/10:F) + PowerSeries.X

noncomputable def simplePole_Z (F : Type*) [Field F] : F⟦X⟧ :=
  PowerSeries.C (1/2:F) *
    (simplePole_T F + PowerSeries.C ((1/10:F)^2) * (simplePole_T F)⁻¹)

noncomputable def simplePole_W (F : Type*) [Field F] : F⟦X⟧ :=
  PowerSeries.C (1/2:F) *
    (simplePole_T F - PowerSeries.C ((1/10:F)^2) * (simplePole_T F)⁻¹)

noncomputable def simplePole_A (F : Type*) [Field F] : F⟦X⟧ :=
  PowerSeries.C (3/2:F)*simplePole_Z F-PowerSeries.C (1/2:F)*simplePole_W F-
    PowerSeries.C (1/4+(5/4)*(1/10:F)^2)

theorem simplePole_T_center :
    PowerSeries.constantCoeff (simplePole_T F) = 1/10 := by simp [simplePole_T]

theorem simplePole_Z_center :
    PowerSeries.constantCoeff (simplePole_Z F) = 1/10 := by
  simp only [simplePole_Z,map_mul,map_add,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_inv,
    simplePole_T_center]
  norm_num

theorem simplePole_W_center :
    PowerSeries.constantCoeff (simplePole_W F) = 0 := by
  simp only [simplePole_W,map_mul,map_sub,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_inv,
    simplePole_T_center]
  norm_num

theorem simplePole_A_center :
    PowerSeries.constantCoeff (simplePole_A F) = simpleHypConstant (1/10) := by
  simp only [simplePole_A,map_mul,map_sub,PowerSeries.constantCoeff_C,
    simplePole_Z_center,simplePole_W_center]
  norm_num [simpleHypConstant,simpleHypZ,simpleHypW]

theorem simplePole_W_first :
    PowerSeries.coeff 1 (simplePole_W F) = 1 := by
  let T := simplePole_T F
  let κ := (1/10:F)
  have htinv : T*T⁻¹=1 := PowerSeries.mul_inv_cancel T (by norm_num [T,simplePole_T_center])
  have hc : PowerSeries.constantCoeff T = κ := simplePole_T_center
  have hx : T-PowerSeries.C κ=PowerSeries.X := by unfold T simplePole_T κ; abel
  have hfac : simplePole_W F =
      PowerSeries.X * (PowerSeries.C (1/2:F) * (T+PowerSeries.C κ)*T⁻¹) := by
    rw [← hx]
    change PowerSeries.C (1/2:F)*(T-PowerSeries.C (κ^2)*T⁻¹) = _
    rw [map_pow]
    linear_combination -(PowerSeries.C (1/2:F))*T*htinv
  rw [hfac,PowerSeries.coeff_one_mul]
  simp only [PowerSeries.coeff_one_X,PowerSeries.constantCoeff_X,map_mul,map_add,hc,
    PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_inv,one_mul,mul_zero,add_zero,κ]
  norm_num

/-- Both signs lift on the same centered b-branch, and give the two finite
nonzero constants of the logarithm argument. -/
theorem simplePole_series_lifts [IsAlgClosed F] {u : F} (hu : Transcendental K u) :
    ∃ s : F, ∃ B R : F⟦X⟧,
      s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1 ∧ Transcendental K (((1+s)/(1-s))^2) ∧
      PowerSeries.constantCoeff B = (9/10)*s ∧
      simpleSeriesQuadratic u (simplePole_A F) B = 0 ∧
      PowerSeries.constantCoeff R = s ∧
      R^2 = (simplePole_W F^2+B^2)*((1-simplePole_Z F)⁻¹)^2 := by
  obtain ⟨s,hs,hs0,hs1,hsm,hsT⟩ := simplePoleAtPositiveKappa_exists hu
  obtain ⟨hB,hB'⟩ := simplePole_graph_center hu hs
  obtain ⟨B,hBc,hFB⟩ := simpleSeriesQuadratic_lift u (simplePole_A F) (by rwa [simplePole_A_center]) hB'
  let N := (simplePole_W F^2+B^2)*((1-simplePole_Z F)⁻¹)^2
  have hN : PowerSeries.constantCoeff N=s^2 := by
    simp only [N,map_mul,map_add,map_sub,map_pow,PowerSeries.constantCoeff_inv,map_one,
      simplePole_Z_center,simplePole_W_center,hBc]
    ring
  obtain ⟨R,hRc,hR⟩ := powerSeries_squareRoot_with_constant N hs0 hN
  exact ⟨s,B,R,hs0,hs1,hsm,hsT,hBc,hFB,hRc,hR⟩

noncomputable def simpleCurveLogArg {F : Type*} [Field F] (r : F) : F :=
  (1+r)/(1-r)

noncomputable def simpleCurveLog {F : Type*} [Field F] (u z w b r : F) : F :=
  2*r*b*(1-z)*((5/4)*z-1/4)/(w*((1/2)*b-u*w))

theorem simplePole_log_order {u s r₀ : F} {B R : F⟦X⟧}
    (hs : s ≠ 0) (hb : PowerSeries.constantCoeff B = (9/10)*s)
    (hr : PowerSeries.constantCoeff R = r₀) (hrn : r₀ ≠ 0) :
    let z : F⸨X⸩ := simplePole_Z F
    let w : F⸨X⸩ := simplePole_W F
    let b : F⸨X⸩ := B
    let r : F⸨X⸩ := R
    (simpleCurveLog (algebraMap F F⸨X⸩ u) z w b r).order = -1 := by
  let j : F⟦X⟧ →+* F⸨X⸩ := HahnSeries.ofPowerSeries ℤ F
  let jF := algebraMap F F⸨X⸩
  have hJC (a : F) : j (PowerSeries.C a) = jF a :=
    (HahnSeries.ofPowerSeries_C a).trans (laurent_algebraMap_C a).symm
  let M := PowerSeries.C (2:F)*R*B*(1-simplePole_Z F)*
    (PowerSeries.C (5/4:F)*simplePole_Z F-PowerSeries.C (1/4:F))
  let D := PowerSeries.C (1/2:F)*B-PowerSeries.C u*simplePole_W F
  have hm : PowerSeries.constantCoeff M ≠ 0 := by
    simp only [M,map_mul,map_sub,map_one,PowerSeries.constantCoeff_C,hr,hb,simplePole_Z_center]
    have he : 2*r₀*(9/10*s)*(1-1/10)*((5/4)*(1/10)-1/4)=-(81/400:F)*(r₀*s) := by ring
    rw [he]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hrn hs)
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
  have hDn : j D ≠ 0 := by
    intro hz
    exact hd (by rw [show D=0 from HahnSeries.ofPowerSeries_injective
      (show j D=j 0 by rwa [map_zero])]; simp)
  have hMn : j M ≠ 0 := by
    intro hz
    exact hm (by rw [show M=0 from HahnSeries.ofPowerSeries_injective
      (show j M=j 0 by rwa [map_zero])]; simp)
  change (simpleCurveLog (jF u) (j (simplePole_Z F)) (j (simplePole_W F)) (j B) (j R)).order = -1
  have he : simpleCurveLog (jF u) (j (simplePole_Z F)) (j (simplePole_W F)) (j B) (j R) =
      j M/(j (simplePole_W F)*j D) := by
    simp only [M,D,simpleCurveLog,map_mul,map_one,map_sub,hJC,map_div₀,map_ofNat]
  rw [he]
  let d := j (simplePole_W F)*j D
  have hdn : d ≠ 0 := mul_ne_zero hWn hDn
  have hdo : d.order=1 := by rw [show d=j (simplePole_W F)*j D from rfl,order_mul hWn hDn,hW,hD,add_zero]
  have h' := congrArg HahnSeries.order (div_mul_cancel₀ (j M) hdn)
  rw [order_mul (div_ne_zero hMn hdn) hdn,hdo,hM] at h'
  change (j M/d).order = -1
  omega

theorem simplePole_logArg_coeff {r : F} {R : F⟦X⟧}
    (hr : PowerSeries.constantCoeff R = r) (h : r ≠ 1) (h' : r ≠ -1) :
    let Y := simpleCurveLogArg (R : F⸨X⸩)
    Y.order = 0 ∧ Y.coeff 0 = simpleCurveLogArg r := by
  let S := (1+R)*(1-R)⁻¹
  have hD : PowerSeries.constantCoeff (1-R) ≠ 0 := by
    simpa [hr] using sub_ne_zero.mpr h.symm
  have hS : PowerSeries.constantCoeff S = simpleCurveLogArg r := by
    simp only [S,simpleCurveLogArg,map_mul,map_add,map_sub,map_one,PowerSeries.constantCoeff_inv,hr,div_eq_mul_inv]
  have hSn : PowerSeries.constantCoeff S ≠ 0 := by
    rw [hS]
    apply div_ne_zero _ (sub_ne_zero.mpr h.symm)
    exact fun he => h' (by linear_combination he)
  let j : F⟦X⟧ →+* F⸨X⸩ := HahnSeries.ofPowerSeries ℤ F
  have hd : j (1-R) ≠ 0 := by
    intro hh
    exact hD (by rw [show (1-R)=0 from HahnSeries.ofPowerSeries_injective
      (show j (1-R)=j 0 by rwa [map_zero])]; simp)
  have hi : j ((1-R)⁻¹) = (j (1-R))⁻¹ := by
    apply mul_left_cancel₀ hd
    rw [mul_inv_cancel₀ hd,← map_mul,PowerSeries.mul_inv_cancel _ hD,map_one]
  have he : simpleCurveLogArg (R : F⸨X⸩) = j S := by
    simp only [S,simpleCurveLogArg,map_mul,hi,map_add,map_sub,map_one,div_eq_mul_inv]
    rfl
  dsimp only
  rw [he]
  refine ⟨laurent_order_zero_of_powerSeries hSn,?_⟩
  change (S : F⸨X⸩).coeff 0 = _
  rw [show (0:ℤ)=((0:ℕ):ℤ) from rfl,LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff,hS]

end Vienna08
