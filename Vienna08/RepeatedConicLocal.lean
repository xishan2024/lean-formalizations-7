module

public import Vienna08.RepeatedStationarity
public import Vienna08.LocalLogResidue

@[expose] public section

open HahnSeries
open scoped PowerSeries LaurentSeries

namespace Vienna08

theorem conic_slope_factor {F : Type*} [CommRing F] (p v u s₀ t x : F) :
    (1+p)*(s₀+t*x)^2-u*(1+x)*(s₀+t*x)+(1+p-v)*x^2+(1-v)*x-p =
      ((1+p)*s₀^2-u*s₀-p) +
      x*((1-v-u*s₀+t*(2*(1+p)*s₀-u)) + x*((1+p-v)-u*t+(1+p)*t^2)) := by ring

/-- Evaluation of the denominator at the tangent direction, without using
irreducibility or global curve infrastructure. -/
theorem conic_tangent_denominator {F : Type*} [Field F] {p v u s₀ : F}
    (h : (1+p)*s₀^2-u*s₀-p = 0) (hL : 2*(1+p)*s₀-u ≠ 0)
    (hp : 1+p ≠ 0) (hv : 1+2*p-v ≠ 0) :
    (1+p-v)-u*(-(1-v-u*s₀)/(2*(1+p)*s₀-u))+
      (1+p)*(-(1-v-u*s₀)/(2*(1+p)*s₀-u))^2 ≠ 0 := by
  intro he
  let L := 2*(1+p)*s₀-u
  let C₀ := 1-v-u*s₀
  have hl : L ≠ 0 := hL
  change (1+p-v)-u*(-C₀/L)+(1+p)*(-C₀/L)^2 = 0 at he
  have he' : (1+p-v)*L^2 + u*C₀*L + (1+p)*C₀^2 = 0 := by
    calc
      _ = ((1+p-v)-u*(-C₀/L)+(1+p)*(-C₀/L)^2)*L^2 := by
        field_simp [hl]
        <;> ring
      _ = 0 := by rw [he,zero_mul]
  dsimp [L,C₀] at he'
  have hn : (1+p)*(1+2*p-v)^2 = 0 := by
    linear_combination he' - (4*(1+p)*(1+p-v)-u^2)*h
  exact (mul_ne_zero hp (pow_ne_zero _ hv)) hn

theorem conic_slope_numerator_simple {F : Type*} [Field F] {p v u s₀ : F}
    (hL : 2*(1+p)*s₀-u ≠ 0) (t : F) :
    1-v-u*s₀+ (-(1-v-u*s₀)/(2*(1+p)*s₀-u)+t)*(2*(1+p)*s₀-u)
      = t*(2*(1+p)*s₀-u) := by
  let L := 2*(1+p)*s₀-u
  have hl : L ≠ 0 := hL
  change 1-v-u*s₀+ (-(1-v-u*s₀)/L+t)*L = t*L
  rw [add_mul, div_mul_cancel₀ _ hl]
  ring

private theorem series_order_zero_of_regular {F : Type*} [Field F] {x : F⸨X⸩}
    (hlo : ∀ n < 0, x.coeff n = 0) (hh : x.coeff 0 ≠ 0) : x.order = 0 := by
  refine le_antisymm (order_le_of_coeff_ne_zero hh) ?_
  by_contra! hn
  exact (ne_zero_of_coeff_ne_zero hh) (coeff_order_eq_zero.mp (hlo x.order hn))

private theorem coe_series_order_zero {F : Type*} [Field F] {x : F⟦X⟧}
    (h : PowerSeries.constantCoeff x ≠ 0) : (x : F⸨X⸩).order = 0 := by
  apply series_order_zero_of_regular
  · intro n hn
    rw [PowerSeries.coeff_coe x, ite_eq_left hn]
  · simpa [PowerSeries.coeff_coe x, PowerSeries.coeff_zero_eq_constantCoeff] using h

private theorem local_order_inverse {F : Type*} [Field F] (x : F⸨X⸩) (hx : x ≠ 0) :
    x⁻¹.order = -x.order := by
  have h := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, order_one] at h
  omega

private theorem order_const {F : Type*} [Field F] {a : F} (h : a ≠ 0) :
    (HahnSeries.C a : F⸨X⸩).order = 0 := by
  simpa [HahnSeries.C_apply] using order_single (a := (0 : ℤ)) h

private theorem coeff_const_zero {F : Type*} [Field F] (a : F) :
    (HahnSeries.C a : F⸨X⸩).coeff 0 = a := by simp [HahnSeries.C_apply]

private theorem const_add_positive_order {F : Type*} [Field F] {b : F} (hb : b ≠ 0)
    {x : F⸨X⸩} (hx : 0 < x.order) : (HahnSeries.C b + x).order = 0 := by
  apply series_order_zero_of_regular
  · intro n hn
    simp only [coeff_add', Pi.add_apply, coeff_eq_zero_of_lt_order (hn.trans hx),
      coeff_eq_zero_of_lt_order (show n < (HahnSeries.C b : F⸨X⸩).order by
        rw [order_const hb]; exact hn), add_zero]
  · simpa only [coeff_add', Pi.add_apply, coeff_const_zero, coeff_eq_zero_of_lt_order hx, add_zero]

/-- A formal Laurent chart on the repeated-spectrum stationary conic in which
the corner coordinate has a simple zero and the stationary logarithmic
factor and B have simple poles. -/
theorem repeatedConic_exists_simple_local_pole {F : Type*} [Field F]
    {p v u s₀ : F} (hp0 : p ≠ 0) (hv0 : v ≠ 0) (hs0 : s₀ ≠ 0)
    (hp : 1+p ≠ 0) (hv : 1+2*p-v ≠ 0)
    (h : (1+p)*s₀^2-u*s₀-p = 0) (hL : 2*(1+p)*s₀-u ≠ 0) :
    ∃ x s H : F⸨X⸩, x.order = 1 ∧ s.order = 0 ∧ s.coeff 0 = s₀ ∧
      (1+HahnSeries.C p)*s^2-HahnSeries.C u*(1+x)*s+
        (1+HahnSeries.C p-HahnSeries.C v)*x^2+(1-HahnSeries.C v)*x-HahnSeries.C p = 0 ∧
      H = s*(x-HahnSeries.C p) /
        ((HahnSeries.C v*s-HahnSeries.C u*x)*x*(1+x)) ∧
      H.order = -1 ∧ (s*H).order = -1 := by
  let L := 2*(1+p)*s₀-u
  let t₀ := -(1-v-u*s₀)/L
  let W := (PowerSeries.C t₀ : F⟦X⟧) + PowerSeries.X
  let Q := PowerSeries.C (1+p-v) - PowerSeries.C u*W + PowerSeries.C (1+p)*W^2
  let w : F⸨X⸩ := W
  let q : F⸨X⸩ := Q
  let X' : F⸨X⸩ := (single 1 1 : F⸨X⸩)
  let x : F⸨X⸩ := HahnSeries.C (-L)*X' / q
  let s : F⸨X⸩ := HahnSeries.C s₀ + w*x
  have hq₀ : PowerSeries.constantCoeff Q ≠ 0 := by
    simpa [Q, W, t₀, L] using conic_tangent_denominator h hL hp hv
  have hq : q.order = 0 := coe_series_order_zero hq₀
  have hqne : q ≠ 0 := by
    intro h'
    have h'' : q.coeff 0 ≠ 0 := by
      simpa [q, PowerSeries.coeff_coe Q, PowerSeries.coeff_zero_eq_constantCoeff] using hq₀
    exact h'' (by simpa [h'])
  have hX : X' ≠ 0 := single_ne_zero one_ne_zero
  have hLC : (HahnSeries.C (-L) : F⸨X⸩) ≠ 0 := by
    exact ne_zero_of_coeff_ne_zero (g := 0) (by rw [coeff_const_zero]; exact neg_ne_zero.mpr hL)
  have hxne : x ≠ 0 := div_ne_zero (mul_ne_zero hLC hX) hqne
  have hx : x.order = 1 := by
    dsimp only [x]
    rw [div_eq_mul_inv, HahnSeries.order_mul (mul_ne_zero hLC hX) (inv_ne_zero hqne),
      HahnSeries.order_mul hLC hX, order_const (neg_ne_zero.mpr hL),
      local_order_inverse q hqne, hq]
    simp [X', order_single one_ne_zero]
  have hw : w = HahnSeries.C t₀ + X' := by
    simp [w,W,X',PowerSeries.coe_add,PowerSeries.coe_C,PowerSeries.coe_X]
  have hqeq : q = HahnSeries.C (1+p-v)-HahnSeries.C u*w+HahnSeries.C (1+p)*w^2 := by
    simp only [q, Q, PowerSeries.coe_add, PowerSeries.coe_sub, PowerSeries.coe_mul,
      PowerSeries.coe_C, pow_two]
    rfl
  have hwx : 0 < (w*x).order := by
    have hW1 : w.coeff 1 = 1 := by
      rw [hw, coeff_add', Pi.add_apply]
      simp [HahnSeries.C_apply, X', coeff_single]
    have hwne : w ≠ 0 := ne_zero_of_coeff_ne_zero (by rw [hW1]; exact one_ne_zero)
    rw [HahnSeries.order_mul hwne hxne,hx]
    have hw0 : 0 ≤ w.order := by
      by_contra! hn
      have h0 : w.coeff w.order = 0 := by
        change ((W : F⟦X⟧) : F⸨X⸩).coeff w.order = 0
        rw [PowerSeries.coeff_coe W, ite_eq_left hn]
      exact hwne (coeff_order_eq_zero.mp h0)
    omega
  have hs : s.order = 0 := const_add_positive_order hs0 hwx
  have hsne : s ≠ 0 := by
    apply ne_zero_of_coeff_ne_zero (g := 0)
    simpa [s, coeff_add', coeff_eq_zero_of_lt_order hwx, coeff_const_zero] using hs0
  have hconic : (1+HahnSeries.C p)*s^2-HahnSeries.C u*(1+x)*s+
        (1+HahnSeries.C p-HahnSeries.C v)*x^2+(1-HahnSeries.C v)*x-HahnSeries.C p = 0 := by
    have hroot : (1+HahnSeries.C p)*(HahnSeries.C s₀ : F⸨X⸩)^2-
        HahnSeries.C u*HahnSeries.C s₀-HahnSeries.C p = 0 := by
      simpa only [map_add,map_sub,map_mul,map_one,map_zero,map_pow] using congrArg (HahnSeries.C : F →+* F⸨X⸩) h
    have hm : 1-HahnSeries.C v-HahnSeries.C u*HahnSeries.C s₀+
        w*((2 : F⸨X⸩)*(1+HahnSeries.C p)*HahnSeries.C s₀-HahnSeries.C u) =
        X' * HahnSeries.C L := by
      rw [hw]
      have hh := conic_slope_numerator_simple (v := v) hL (0 : F)
      simp only [zero_mul, add_zero] at hh
      have h00 : 1-HahnSeries.C v-HahnSeries.C u*HahnSeries.C s₀+
          HahnSeries.C t₀*((2 : F⸨X⸩)*(1+HahnSeries.C p)*HahnSeries.C s₀-HahnSeries.C u) = 0 := by
        simpa only [map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] using congrArg (HahnSeries.C : F →+* F⸨X⸩) hh
      have hLC' : (HahnSeries.C L : F⸨X⸩) =
          (2 : F⸨X⸩)*(1+HahnSeries.C p)*HahnSeries.C s₀-HahnSeries.C u := by
        simp only [L, map_sub, map_mul, map_add, map_one, map_ofNat]
      rw [hLC']
      linear_combination h00
    have hqeq' : q = (1+HahnSeries.C p-HahnSeries.C v)-HahnSeries.C u*w+(1+HahnSeries.C p)*w^2 := by
      simpa only [map_add,map_sub,map_one] using hqeq
    have hx' : x*q = -(X' * HahnSeries.C L) := by
      dsimp only [x]
      rw [div_mul_cancel₀ _ hqne, map_neg]
      ring
    dsimp only [s]
    calc
      _ = (1+HahnSeries.C p)*(HahnSeries.C s₀+w*x)^2-
          HahnSeries.C u*(1+x)*(HahnSeries.C s₀+w*x)+(1+HahnSeries.C p-HahnSeries.C v)*x^2+
          (1-HahnSeries.C v)*x-HahnSeries.C p := by ring
      _ = 0 := by
        rw [conic_slope_factor, hroot, zero_add, hm, ← hqeq', hx', add_neg_cancel, mul_zero]
  let A := s*(x-HahnSeries.C p)
  let B := HahnSeries.C v*s-HahnSeries.C u*x
  let H := A / (B*x*(1+x))
  have hxm : (x-HahnSeries.C p).order = 0 := by
    have hh := const_add_positive_order (neg_ne_zero.mpr hp0) (show 0 < x.order by rw [hx]; omega)
    simpa only [map_neg, sub_eq_add_neg, add_comm] using hh
  have hone : (1+x).order = 0 := by
    have hh := const_add_positive_order (one_ne_zero : (1:F) ≠ 0) (show 0 < x.order by rw [hx]; omega)
    simpa only [map_one] using hh
  have hB' : B = HahnSeries.C (v*s₀) + ((HahnSeries.C v*w-HahnSeries.C u)*x) := by
    dsimp only [B,s]
    rw [map_mul]
    ring
  let P := PowerSeries.C v*W-PowerSeries.C u
  have hP : (P : F⸨X⸩) = HahnSeries.C v*w-HahnSeries.C u := by
    rw [PowerSeries.coe_sub, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_C]
    try rfl
  have hP0 : 0 ≤ (P : F⸨X⸩).order := by
    by_contra! hn
    have h0 : (P : F⸨X⸩).coeff (P : F⸨X⸩).order = 0 := by
      rw [PowerSeries.coeff_coe P, ite_eq_left hn]
    have hPzero := coeff_order_eq_zero.mp h0
    rw [hPzero, order_zero] at hn
    exact lt_irrefl _ hn
  have hunit (c : F) (hc : c ≠ 0) {f : F⸨X⸩} (hsmall : 0 < f.order) :
      HahnSeries.C c+f ≠ (0 : F⸨X⸩) := by
    apply ne_zero_of_coeff_ne_zero (g := 0)
    simpa [coeff_add', coeff_const_zero, coeff_eq_zero_of_lt_order hsmall] using hc
  obtain ⟨hBo,hBne⟩ : B.order = 0 ∧ B ≠ 0 := by
    rw [hB',← hP]
    by_cases hzero : (P : F⸨X⸩) = 0
    · rw [hzero,zero_mul,add_zero]
      exact ⟨order_const (mul_ne_zero hv0 hs0), by
        apply ne_zero_of_coeff_ne_zero (g := 0)
        rw [coeff_const_zero]
        exact mul_ne_zero hv0 hs0⟩
    · have hsmall : 0 < ((P : F⸨X⸩)*x).order := by
        rw [HahnSeries.order_mul hzero hxne,hx]
        omega
      exact ⟨const_add_positive_order (mul_ne_zero hv0 hs0) hsmall,
        hunit _ (mul_ne_zero hv0 hs0) hsmall⟩
  have hxpos : 0 < x.order := by rw [hx]; omega
  have hxmne : x-HahnSeries.C p ≠ 0 := by
    simpa [sub_eq_add_neg,add_comm] using hunit (-p) (neg_ne_zero.mpr hp0) hxpos
  have h1ne : 1+x ≠ 0 := by simpa using hunit (1:F) one_ne_zero hxpos
  have hAne : A ≠ 0 := mul_ne_zero hsne hxmne
  have hden : B*x*(1+x) ≠ 0 := mul_ne_zero (mul_ne_zero hBne hxne) h1ne
  have hH : H.order = -1 := by
    change (A / (B*x*(1+x))).order = -1
    rw [div_eq_mul_inv, HahnSeries.order_mul hAne (inv_ne_zero hden), local_order_inverse _ hden,
      HahnSeries.order_mul (mul_ne_zero hBne hxne) h1ne, HahnSeries.order_mul hBne hxne,
      hBo,hx,hone]
    change (s*(x-HahnSeries.C p)).order + -(0+1+0) = -1
    rw [HahnSeries.order_mul hsne hxmne, hs, hxm]
    norm_num
  have hsval : s.coeff 0 = s₀ := by
    simp only [s,coeff_add',Pi.add_apply,coeff_const_zero,coeff_eq_zero_of_lt_order hwx,add_zero]
  refine ⟨x,s,H,hx,hs,hsval,hconic,rfl,hH,?_⟩
  rw [HahnSeries.order_mul hsne (div_ne_zero hAne hden),hs,hH,zero_add]

end Vienna08
