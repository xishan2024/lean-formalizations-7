module
public import Vienna08.SimpleActualStationarity
public import Vienna08.RepeatedActualCurvePoint

@[expose] public section

open Set Filter
open scoped Topology

namespace Vienna08

set_option maxHeartbeats 1100000

theorem simpleCurve_of_stationary {p δ v u R w x s r : ℝ}
    (hp : 1+p ≠ 0) (hR : 1+R ≠ 0) (hrr : 1-r^2 ≠ 0)
    (hR2 : R^2=x^2+w^2) (hr2 : r^2=x^2+s^2)
    (hδ : δ=(1+p)*w/(1+R))
    (hm : (v*x+u*s-r^2)/(1-r^2)=(R-p)/(1+R)) :
    simpleSpectrumCurve p δ v u (R/(1+R)) (x/(1+R)) (s/(1+R)) r := by
  have hκ : δ/(1+p)=w/(1+R) := by
    rw [hδ]
    field_simp [hR,hp]
  have hm' : (v*x+u*s-r^2)*(1+R)=(R-p)*(1-r^2) := by
    field_simp [hrr,hR] at hm
    linear_combination hm
  unfold simpleSpectrumCurve
  dsimp only
  rw [hκ]
  refine ⟨?_,?_,?_⟩
  · field_simp [hR]; linear_combination hR2
  · field_simp [hR]; linear_combination -hm'-(1+p)*hr2+(1+p)*hR2
  · field_simp [hR]; linear_combination hr2

/-- The three equations for the actual stationary point yield the exact
affine algebraic curve (10) of the simple-spectrum manuscript example. -/
theorem simple_optimum_actual_curve {u : ℝ} (hu : SimpleParameter u)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (simpleSpectrumFamily u)) pptPauliDomain q) :
    ∃ x η s r : ℝ,
      (x,η,s) ∈ simpleHyperbolicDomain ∧
      affineState pauliBasis q = simpleHyperbolicChart (x,η,s) ∧
      0<r ∧ r<1 ∧ r^2=x^2+s^2 ∧
      let R := x*Real.cosh η
      (1/8 : ℝ)=(1+1/4)*x*Real.sinh η/(1+R) ∧
      ((1/2)*x+u*s-r^2)/(1-r^2)=(R-1/4)/(1+R) ∧
      ((1/2)*s-u*x)*repeatedLogH r=s*(R-1/4)/(x*(1+R)) ∧
      simpleSpectrumCurve (1/4) (1/8) (1/2) u (R/(1+R)) (x/(1+R)) (s/(1+R)) r := by
  obtain ⟨⟨x,η,s⟩,hz,heq,hmax⟩ := simpleChart_traceLog_localMax hu hq hmin
  obtain ⟨hx,hrs⟩ := hz
  let r := repeatedRadius x s
  have hr : 0<r := repeatedRadius_pos hx
  have hr1 : r<1 := repeatedRadius_lt_one hx hrs
  have hr2 : r^2=x^2+s^2 := (repeatedRadius_sq x s).trans (add_comm _ _)
  let R := x*Real.cosh η
  let w := x*Real.sinh η
  have hr₂ : R^2=x^2+w^2 := by
    dsimp [R,w]
    linear_combination x^2*Real.cosh_sq_sub_sinh_sq η
  have hh' := simpleStationary_three_equations (p := 1/4) (δ := 1/8) (v := 1/2) (u := u)
    hx hr hr1 hr2
    (simple_optimum_directional_eq_zero hx hrs hmax)
  obtain ⟨hδ,hm,hc⟩ := hh'
  refine ⟨x,η,s,r,⟨hx,hrs⟩,heq,hr,hr1,hr2,hδ,hm,hc,?_⟩
  apply simpleCurve_of_stationary (w := w) (by norm_num)
    (by dsimp [R]; positivity) (by nlinarith) hr₂ hr2 (by simpa [w,R,mul_assoc] using hδ) hm

end Vienna08
