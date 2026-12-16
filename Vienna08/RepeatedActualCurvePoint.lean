module
public import Vienna08.RepeatedActualStationarity
@[expose] public section
open Set
namespace Vienna08
set_option maxHeartbeats 750000

theorem repeatedLogH_pos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    0 < repeatedLogH r := by
  unfold repeatedLogH
  exact div_pos (sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))) (by positivity)

noncomputable def repeatedLogY (r : ℝ) : ℝ := (1+r)/(1-r)

noncomputable def repeatedRationalB (p v u x s : ℝ) : ℝ :=
  s^2*(x-p)/(x*(1+x)*(v*s-u*x))

noncomputable def repeatedRationalZ (p v u x s r : ℝ) : ℝ :=
  2*r*s*(x-p)/(x*(1+x)*(v*s-u*x))

theorem repeatedStationary_RationalBZ {p v u x s r : ℝ}
    (hpv : p ≠ v) (hu : 0 < u) (hx : 0 < x) (hr : 0 < r) (hr1 : r < 1)
    (hsq : r^2 = x^2+s^2)
    (hstat : repeatedStationary p v u x s (r^2) (repeatedLogH r)) :
    s ≠ 0 ∧ (v*s-u*x) ≠ 0 ∧
      repeatedRationalB p v u x s = s*repeatedLogH r ∧
      repeatedRationalZ p v u x s r = Real.log (repeatedLogY r) := by
  have hsn := repeatedStationary_s_ne_zero hu hx (repeatedLogH_pos hr hr1).ne' hstat
  have hvu := repeatedStationary_direction_ne_zero hpv hsq (pow_pos hr 2) hx hsn hstat
  have hden : x*(1+x)*(v*s-u*x) ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' (by linarith)) hvu
  have hH : repeatedLogH r = s*(x-p)/(x*(1+x)*(v*s-u*x)) := by
    apply (eq_div_iff hden).mpr
    linear_combination hstat.2
  refine ⟨hsn,hvu,?_,?_⟩
  · rw [hH]
    unfold repeatedRationalB
    ring
  · have hs : repeatedRationalZ p v u x s r = 2*r*repeatedLogH r := by
      rw [hH]
      unfold repeatedRationalZ
      ring
    rw [hs]
    unfold repeatedLogH repeatedLogY
    rw [Real.log_div (by positivity) (by linarith)]
    field_simp [hr.ne']

/-- The actual optimizer evaluates the conic and logarithmic relation of (5)–(7).
This does not yet say whether the corresponding function field embeds into
any differential extension, nor does it complete the nonexpressibility result. -/
theorem repeated_optimum_curvePoint {u : ℝ} (hu : RepeatedParameter u)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (repeatedSpectrumFamily u)) pptPauliDomain q) :
    ∃ x s r : ℝ, (x,s) ∈ repeatedOptimizerParameterDomain ∧
      affineState pauliBasis q = rho x 0 x s ∧
      0 < r ∧ r < 1 ∧ r^2 = x^2+s^2 ∧
      stationaryConic (1/4) (1/2) u x s ∧
      s ≠ 0 ∧ ((1/2 : ℝ)*s-u*x) ≠ 0 ∧
      repeatedRationalB (1/4) (1/2) u x s = s*repeatedLogH r ∧
      repeatedRationalZ (1/4) (1/2) u x s r = Real.log (repeatedLogY r) := by
  obtain ⟨x,s,hxs,hq',hstat⟩ := repeated_optimum_is_stationary hu hq hmin
  let r := repeatedRadius x s
  have hx' : 0 < x ∧ x^2+s^2 < 1 := hxs
  have hsq : r^2=x^2+s^2 := (repeatedRadius_sq x s).trans (add_comm _ _)
  have hr := repeatedRadius_pos (s := s) hx'.1
  have hr1 := repeatedRadius_lt_one hx'.1 hx'.2
  have hconic := repeatedStationary_conic rfl hstat
  rw [← hsq] at hstat
  have hfields := repeatedStationary_RationalBZ (by norm_num : (1/4 : ℝ) ≠ 1/2)
    hu.1 hx'.1 hr hr1 hsq hstat
  exact ⟨x,s,r,hxs,hq',hr,hr1,hsq,hconic,hfields⟩

end Vienna08
