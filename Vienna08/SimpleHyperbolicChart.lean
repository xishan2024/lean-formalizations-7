module
public import Vienna08.SimpleOptimizerChart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

open Set
open scoped Topology ComplexOrder

namespace Vienna08

theorem simple_hyperbolic_coordinates {R w x : ℝ} (hx : 0<x) (hw : |w|<R)
    (hR : R^2=x^2+w^2) :
    let η := Real.log ((R+w)/x)
    R=x*Real.cosh η ∧ w=x*Real.sinh η := by
  let η := Real.log ((R+w)/x)
  have hp : 0 < R+w := by linarith [(abs_lt.mp hw).1]
  have hE : Real.exp η = (R+w)/x := Real.exp_log (div_pos hp hx)
  have hEm : Real.exp (-η) = (R-w)/x := by
    rw [Real.exp_neg,hE]
    field_simp [hp.ne',hx.ne']
    nlinarith
  have hcosh : R=x*Real.cosh η := by
    rw [Real.cosh_eq,hE,hEm]
    field_simp [hx.ne']
    ring
  refine ⟨hcosh,?_⟩
  have hs := Real.sinh_sub_cosh η
  rw [hEm] at hs
  have he : x*((R-w)/x)=R-w := by field_simp [hx.ne']
  linear_combination hcosh-x*hs+he

noncomputable def simpleHyperbolicChart (z : ℝ × ℝ × ℝ) : Operator :=
  rho (z.1*Real.cosh z.2.1) (z.1*Real.sinh z.2.1) z.1 z.2.2

def simpleHyperbolicDomain : Set (ℝ × ℝ × ℝ) :=
  {z | 0<z.1 ∧ z.1^2+z.2.2^2<1}

theorem simpleHyperbolicDomain_open : IsOpen simpleHyperbolicDomain := by
  change IsOpen ({z : ℝ × ℝ × ℝ | 0<z.1} ∩ {z | z.1^2+z.2.2^2<1})
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt ((continuous_fst.pow 2).add ((continuous_snd.snd).pow 2)) continuous_const)

theorem simpleHyperbolicChart_PPT {z : ℝ × ℝ × ℝ} (hz : z ∈ simpleHyperbolicDomain) :
    isPPT (simpleHyperbolicChart z) := by
  obtain ⟨hx,hs⟩ := hz
  have hh := Real.cosh_sq_sub_sinh_sq z.2.1
  have hc := Real.cosh_pos z.2.1
  have ha : |Real.sinh z.2.1| < Real.cosh z.2.1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  refine manuscriptSimpleChart_PPT hx ?_ hs ?_
  · rw [abs_mul,abs_of_pos hx]
    exact mul_lt_mul_of_pos_left ha hx
  · have h := congrArg (fun y : ℝ => z.1^2*y) hh
    linear_combination h

theorem simple_optimum_hyperbolic_chart {u : ℝ} (hu : SimpleParameter u)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (simpleSpectrumFamily u)) pptPauliDomain q) :
    ∃ z ∈ simpleHyperbolicDomain, affineState pauliBasis q = simpleHyperbolicChart z := by
  obtain ⟨R,w,x,s,hx,hw,hr,hR,heq⟩ := simple_optimum_manuscript_chart hu hq hmin
  obtain ⟨hR',hw'⟩ := simple_hyperbolic_coordinates hx hw hR
  refine ⟨(x,Real.log ((R+w)/x),s),⟨hx,hr⟩,?_⟩
  rw [heq]
  change rho R w x s = rho (x*Real.cosh (Real.log ((R+w)/x)))
    (x*Real.sinh (Real.log ((R+w)/x))) x s
  rw [← hR',← hw']

theorem simpleChart_traceLog_localMax {u : ℝ} (hu : SimpleParameter u)
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (simpleSpectrumFamily u)) pptPauliDomain q) :
    ∃ z ∈ simpleHyperbolicDomain, affineState pauliBasis q = simpleHyperbolicChart z ∧
      IsLocalMax (fun z => traceLog (simpleSpectrumFamily u) (simpleHyperbolicChart z)) z := by
  obtain ⟨z,hz,heq⟩ := simple_optimum_hyperbolic_chart hu hq hmin
  refine ⟨z,hz,heq,?_⟩
  -- Positive-definite candidates form a neighborhood of the optimum.
  have hpos (w : ℝ × ℝ × ℝ) (hw : w ∈ simpleHyperbolicDomain) :
      (simpleHyperbolicChart w).PosDef := by
    obtain ⟨hx,hxs⟩ := hw
    have hh := Real.cosh_sq_sub_sinh_sq w.2.1
    have hcosh := Real.cosh_pos w.2.1
    have hlt : |Real.sinh w.2.1|<Real.cosh w.2.1 := by
      rw [abs_lt]; constructor <;> nlinarith
    have hP : 0 < w.1*Real.cosh w.2.1 + w.1*Real.sinh w.2.1 := by
      rw [← mul_add]; exact mul_pos hx (by linarith [(abs_lt.mp hlt).1])
    have hM : 0 < w.1*Real.cosh w.2.1 - w.1*Real.sinh w.2.1 := by
      rw [← mul_sub]; exact mul_pos hx (by linarith [(abs_lt.mp hlt).2])
    change (rho (w.1*Real.cosh w.2.1) (w.1*Real.sinh w.2.1) w.1 w.2.2).PosDef
    exact positiveDefinite_iff_matrix.mp (rho_positiveDefinite _ _ _ _
      (by linarith [mul_pos hx hcosh]) (by nlinarith) (by nlinarith) hP hM)
  filter_upwards [simpleHyperbolicDomain_open.mem_nhds hz] with w hw
  let q' := pauliCoordinates (simpleHyperbolicChart w)
  have hPPT := simpleHyperbolicChart_PPT hw
  have heq' : affineState pauliBasis q' = simpleHyperbolicChart w :=
    affinePauli_reconstruct hPPT.1.1.1 hPPT.1.2
  have hq' : q' ∈ pptPauliDomain := by
    change isPPT (affineState pauliBasis q')
    rwa [heq']
  have hρ := positiveSemidefinite_iff_matrix.mp (simpleSpectrumFamily_density hu).1
  have hcmp : extendedEntropyObjective (simpleSpectrumFamily u) q ≤
      extendedEntropyObjective (simpleSpectrumFamily u) q' := hmin hq'
  have hPosq : (affineState pauliBasis q).PosDef := by rw [heq]; exact hpos z hz
  have hPosq' : (affineState pauliBasis q').PosDef := by rw [heq']; exact hpos w hw
  rw [extendedEntropyObjective_strict hρ (positiveDefinite_iff_matrix.mpr hPosq),
    extendedEntropyObjective_strict hρ (positiveDefinite_iff_matrix.mpr hPosq')] at hcmp
  have hh := EReal.coe_le_coe_iff.mp hcmp
  change -traceLog (simpleSpectrumFamily u) (affineState pauliBasis q) ≤
    -traceLog (simpleSpectrumFamily u) (affineState pauliBasis q') at hh
  rw [heq,heq'] at hh
  exact neg_le_neg_iff.mp hh

end Vienna08
