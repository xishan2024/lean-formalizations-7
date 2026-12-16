module

public import Vienna08.RepeatedConicLocal
public import Vienna08.FormalSquareRoot

@[expose] public section

open HahnSeries
open scoped PowerSeries LaurentSeries

namespace Vienna08

variable {K : Type*} [Field K] [CharZero K]

private theorem formal_order_zero_of_regular {a : K⸨X⸩}
    (ha : ∀ n < 0, a.coeff n = 0) (h0 : a.coeff 0 ≠ 0) : a.order = 0 := by
  refine le_antisymm (order_le_of_coeff_ne_zero h0) ?_
  by_contra! hn
  exact (ne_zero_of_coeff_ne_zero h0) (coeff_order_eq_zero.mp (ha _ hn))

private theorem coeff_zero_div_units {a b : K⸨X⸩}
    (ha : a.order = 0) (hb : b.order = 0) (hb0 : b.coeff 0 ≠ 0) :
    (a / b).coeff 0 = a.coeff 0 / b.coeff 0 := by
  have hbn := ne_zero_of_coeff_ne_zero hb0
  have hi := HahnSeries.order_mul hbn (inv_ne_zero hbn)
  rw [mul_inv_cancel₀ hbn, order_one, hb, zero_add] at hi
  have hi' : b⁻¹.order = 0 := hi.symm
  have h (c : K⸨X⸩) (hc : c.order = 0) :
      (c*b⁻¹).coeff 0 = c.coeff 0 * b⁻¹.coeff 0 := by
    have he : c.order + b⁻¹.order = 0 := by rw [hc,hi',zero_add]
    have hh := coeff_mul_order_add_order c b⁻¹
    rw [he, leadingCoeff_eq, leadingCoeff_eq, hc, hi'] at hh
    exact hh
  have hh := h b hb
  rw [mul_inv_cancel₀ hbn, coeff_one, if_pos rfl] at hh
  have hI : b⁻¹.coeff 0 = (b.coeff 0)⁻¹ := by
    apply mul_left_cancel₀ hb0
    rw [← hh, mul_inv_cancel₀ hb0]
  rw [div_eq_mul_inv a b, h a ha,hI, ← div_eq_mul_inv]

/-- In both prescribed square-root branches, the exact term really has a
simple pole, while the logarithm argument has the finite nonzero value used in
the repeated-spectrum obstruction. This is a local statement. -/
theorem repeatedConic_local_branch {x s H : K⸨X⸩} {s₀ : K}
    (hx : x.order = 1) (hs : s.order = 0) (hsval : s.coeff 0 = s₀)
    (hH : H.order = -1) (hs0 : s₀ ≠ 0) (hs1 : s₀ ≠ 1) (hsm : s₀ ≠ -1) :
    ∃ r : K⸨X⸩, r^2 = x^2+s^2 ∧ r.coeff 0 = s₀ ∧ r.order = 0 ∧
      (HahnSeries.C (2:K)*r*H).order = -1 ∧
      ((1+r)/(1-r)).coeff 0 = (1+s₀)/(1-s₀) := by
  let X := (PowerSeries.X : K⟦X⟧)*x.powerSeriesPart
  let S := s.powerSeriesPart
  have hX : (X : K⸨X⸩) = x := by
    simpa only [X, pow_one] using LaurentSeries.X_order_mul_powerSeriesPart
      (n := 1) (show ((1 : ℕ) : ℤ) = x.order by simpa using hx.symm)
  have hS : (S : K⸨X⸩) = s := by
    simpa only [S, pow_zero, one_mul] using LaurentSeries.X_order_mul_powerSeriesPart
      (n := 0) (show ((0 : ℕ) : ℤ) = s.order by simpa using hs.symm)
  have hSc : S.constantCoeff = s₀ := by
    have hh := LaurentSeries.coeff_coe_powerSeries S 0
    rw [hS,PowerSeries.coeff_zero_eq_constantCoeff] at hh
    change s.coeff (0 : ℤ) = S.constantCoeff at hh
    rw [hsval] at hh
    exact hh.symm
  let P := X^2+S^2
  have hP : P.constantCoeff = s₀^2 := by
    simp [P,X,hSc]
  obtain ⟨R,hR,hR2⟩ := powerSeries_squareRoot_with_constant P hs0 hP
  let r : K⸨X⸩ := R
  have hr : r^2 = x^2+s^2 := by
    have hh := congrArg (fun P : K⟦X⟧ => (P : K⸨X⸩)) hR2
    simpa only [r,P,pow_two,PowerSeries.coe_add,PowerSeries.coe_mul,hX,hS] using hh
  have hrval : r.coeff 0 = s₀ := by
    simpa [r, PowerSeries.coeff_coe R, PowerSeries.coeff_zero_eq_constantCoeff] using hR
  have hrc (n : ℤ) (hn : n < 0) : r.coeff n = 0 := by
    rw [show r = (R : K⸨X⸩) from rfl,PowerSeries.coeff_coe R,ite_eq_left hn]
  have hrne : r ≠ 0 := ne_zero_of_coeff_ne_zero (by rw [hrval]; exact hs0)
  have hrord : r.order = 0 := formal_order_zero_of_regular hrc (by rw [hrval]; exact hs0)
  have hone (n : ℤ) (hn : n < 0) : (1 : K⸨X⸩).coeff n = 0 := by
    rw [coeff_one, ite_eq_right hn.ne]
  have hmval : ((1 : K⸨X⸩)-r).coeff 0 = 1-s₀ := by
    simp only [coeff_sub,Pi.sub_apply,coeff_one,ite_true,hrval]
  have hpval : ((1 : K⸨X⸩)+r).coeff 0 = 1+s₀ := by
    simp only [coeff_add',Pi.add_apply,coeff_one,ite_true,hrval]
  have hmon : ((1 : K⸨X⸩)-r).coeff 0 ≠ 0 := by rw [hmval]; exact sub_ne_zero.mpr hs1.symm
  have hpon : ((1 : K⸨X⸩)+r).coeff 0 ≠ 0 := by
    rw [hpval, add_comm]
    intro he
    apply hsm
    linear_combination he
  have hm : ((1 : K⸨X⸩)-r).order = 0 := formal_order_zero_of_regular
    (fun n hn => by simp only [coeff_sub, Pi.sub_apply,hone n hn,hrc n hn,sub_self]) hmon
  have hplus : ((1 : K⸨X⸩)+r).order = 0 := formal_order_zero_of_regular
    (fun n hn => by simp only [coeff_add', Pi.add_apply,hone n hn,hrc n hn,add_zero]) hpon
  refine ⟨r,hr,hrval,hrord,?_,?_⟩
  · have htwo : (HahnSeries.C (2 : K) : K⸨X⸩) ≠ 0 := by simp
    have hHne : H ≠ 0 := by intro he; rw [he,order_zero] at hH; omega
    rw [HahnSeries.order_mul (mul_ne_zero htwo hrne) hHne,
      HahnSeries.order_mul htwo hrne, hrord,hH]
    simp [HahnSeries.C_apply, order_single (show (2 : K) ≠ 0 by norm_num)]
  · rw [coeff_zero_div_units hplus hm hmon, hpval, hmval]

/-- The two explicit formal places over x=0 give simple poles of the
stationary exact term and a transcendental ratio of the two finite values of
the logarithm argument. This is the local comparison in equation (8). -/
theorem repeatedConic_two_local_poles {F : Type*} [Field F] [CharZero F] [Algebra K F]
    {p : K} (hp0 : p ≠ 0) {v u s₀ : F} (hv0 : v ≠ 0)
    (hp : 1+algebraMap K F p ≠ 0) (hv : 1+2*algebraMap K F p-v ≠ 0)
    (hu : Transcendental K u)
    (h : (1+algebraMap K F p)*s₀^2-u*s₀-algebraMap K F p = 0) :
    ∃ x s H r₁ r₂ : F⸨X⸩, x.order = 1 ∧
      r₁^2 = x^2+s^2 ∧ r₂^2 = x^2+s^2 ∧
      r₁.coeff 0 = s₀ ∧ r₂.coeff 0 = -s₀ ∧
      (HahnSeries.C (2:F)*r₁*H).order = -1 ∧ (HahnSeries.C (2:F)*r₂*H).order = -1 ∧
      (1+HahnSeries.C (algebraMap K F p))*s^2-HahnSeries.C u*(1+x)*s+
        (1+HahnSeries.C (algebraMap K F p)-HahnSeries.C v)*x^2+
          (1-HahnSeries.C v)*x-HahnSeries.C (algebraMap K F p)=0 ∧
      H = s*(x-HahnSeries.C (algebraMap K F p)) /
        ((HahnSeries.C v*s-HahnSeries.C u*x)*x*(1+x)) ∧
      Transcendental K (((1+r₁)/(1-r₁)).coeff 0 / ((1+r₂)/(1-r₂)).coeff 0) := by
  obtain ⟨hs0,hs1,hsm,hRatio⟩ := repeatedCurve_pole_ratio_transcendental hp0 hu h
  let pF := algebraMap K F p
  have hpF : pF ≠ 0 := (map_ne_zero (algebraMap K F)).2 hp0
  have hL : 2*(1+pF)*s₀-u ≠ 0 := by
    intro hz
    have hsq : (2*(1+pF)*s₀-u)^2 = u^2 + 4*pF*(1+pF) := by
      linear_combination 4*(1+pF)*h
    rw [hz, zero_pow (by decide)] at hsq
    have hAlg : IsAlgebraic K (u^2) := by
      rw [show u^2 = -(4*pF*(1+pF)) by linear_combination -hsq]
      have h' : -(4*pF*(1+pF)) = algebraMap K F (-(4*p*(1+p))) := by simp only [pF,map_neg,map_mul,map_add,map_one,map_ofNat]
      rw [h']
      exact isAlgebraic_algebraMap _
    exact (hu.pow (by decide : 0 < (2:ℕ))) hAlg
  obtain ⟨x,s,H,hx,hs,hsval,hcon,hHf,hH,_⟩ :=
    repeatedConic_exists_simple_local_pole hpF hv0 hs0 hp hv h hL
  obtain ⟨r₁,hr1,hv1,_,hz1,hy1⟩ := repeatedConic_local_branch hx hs hsval hH hs0 hs1 hsm
  have hs' : (-s).order = 0 := by simpa using hs
  have hsv' : (-s).coeff 0 = -s₀ := by simp [hsval]
  have hs0' : -s₀ ≠ 0 := neg_ne_zero.mpr hs0
  have hs1' : -s₀ ≠ 1 := by intro he; apply hsm; linear_combination -he
  have hsm' : -s₀ ≠ -1 := by intro he; apply hs1; linear_combination -he
  obtain ⟨r₂,hr2,hv2,_,hz2,hy2⟩ :=
    repeatedConic_local_branch hx hs' hsv' hH hs0' hs1' hsm'
  refine ⟨x,s,H,r₁,r₂,hx,hr1,by simpa using hr2,hv1,hv2,hz1,hz2,hcon,hHf,?_⟩
  rw [hy1,hy2]
  have h₁ : 1-s₀ ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h₂ : 1+s₀ ≠ 0 := by intro he; apply hsm; linear_combination he
  rw [show ((1+s₀)/(1-s₀))/((1 + -s₀)/(1 - -s₀)) = ((1+s₀)/(1-s₀))^2 by
    rw [← sub_eq_add_neg 1 s₀,sub_neg_eq_add]
    field_simp [h₁,h₂] <;> ring]
  exact hRatio

end Vienna08
