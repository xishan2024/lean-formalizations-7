module
public import Vienna08.OptimizerLiouvillianBase
public import Vienna08.RepeatedTraceFormula

@[expose] public section

open Filter Set
open scoped Topology

namespace Vienna08

theorem repeatedFamily_projectorSum (p u v r : ℝ) (hr : r ≠ 0) :
    rho p 0 v u =
      ∑ k, chartEigenvalues p r k • actualChartProjectors (u/r : ℝ) (v/r : ℝ) k := by
  let phi := chartOrder
  apply phi.injective
  rw [map_sum]
  simp only [map_smul,show ∀ k, phi (actualChartProjectors (u/r : ℝ) (v/r : ℝ) k) =
    twoChartProjectors (u/r : ℝ) (v/r : ℝ) k by
      intro k
      exact AlgEquiv.apply_symm_apply chartOrder _]
  rw [Fin.sum_univ_three]
  ext (i|i) (j|j) <;>
    rcases qubitZeroOrOne i with rfl|rfl <;> rcases qubitZeroOrOne j with rfl|rfl
  all_goals
    simp [phi,chartOrder,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,Matrix.submatrix_apply,
      evenOddBasis,chartEigenvalues,twoChartProjectors,blochPlus,rho,Matrix.add_apply,
      Matrix.smul_apply,Complex.real_smul]
  all_goals
    try field_simp [hr]
    try ring

theorem repeatedFamily_resolventLog_spectral {p u v r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hr1 : r < 1) (hsq : u^2+v^2 = r^2) :
    resolventLog (rho p 0 v u) =
      ∑ k, Real.log (chartEigenvalues p r k) • actualChartProjectors (u/r : ℝ) (v/r : ℝ) k := by
  have h : (((u/r : ℝ) : ℂ))^2 + (((v/r : ℝ) : ℂ))^2 = 1 := by
    exact_mod_cast (show (u/r)^2+(v/r)^2=1 by
      rw [div_pow,div_pow,← add_div,hsq,div_self (pow_ne_zero _ hr.ne')])
  rw [repeatedFamily_projectorSum p u v r hr.ne']
  exact resolventLog_projectorSum _ (actualChartProjectors_sum _ _)
    (actualChartProjectors_mul h) _ (chartEigenvalues_pos hp hr hr1)

theorem repeatedFamily_selfTraceLog_explicit {p u v r : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hr1 : r < 1) (hsq : u^2+v^2 = r^2) :
    traceLog (rho p 0 v u) (rho p 0 v u) =
      chartEigenvalues p r 0 * Real.log (chartEigenvalues p r 0) +
        chartEigenvalues p r 1 * Real.log (chartEigenvalues p r 1) +
        2*chartEigenvalues p r 2 * Real.log (chartEigenvalues p r 2) := by
  unfold traceLog
  rw [repeatedFamily_resolventLog_spectral hp hr hr1 hsq,Finset.mul_sum,Matrix.trace_sum]
  simp only [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul]
  rw [Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,repeated_trace_projector]
  have hC : u*(u/r)+v*(v/r) = r := by
    field_simp [hr.ne']
    simpa [sq] using hsq
  have h0 : chartWeights p v u (u/r) (v/r) 0 = chartEigenvalues p r 0 := by
    norm_num [chartWeights,chartEigenvalues]
    rw [add_assoc,hC]
  have h1 : chartWeights p v u (u/r) (v/r) 1 = chartEigenvalues p r 1 := by
    norm_num [chartWeights,chartEigenvalues]
    rw [sub_sub,hC]
  have h2 : chartWeights p v u (u/r) (v/r) 2 = 2*chartEigenvalues p r 2 := by
    norm_num [chartWeights,chartEigenvalues]
    ring
  rw [Fin.sum_univ_three]
  simp only [repeated_trace_projector,h0,h1,h2]
  ring

noncomputable def repeatedInputRadius (u : ℝ) := Real.sqrt (u^2+(1/2)^2)
noncomputable def repeatedInputLambda (k : Fin 3) (u : ℝ) :=
  chartEigenvalues (1/4) (repeatedInputRadius u) k

theorem repeatedInputRadius_sq (u : ℝ) : (repeatedInputRadius u)^2 = u^2+(1/2)^2 :=
  Real.sq_sqrt (by positivity)

theorem repeatedInputRadius_range {u : ℝ} (hu : RepeatedParameter u) :
    0 < repeatedInputRadius u ∧ repeatedInputRadius u < 1 := by
  have hpos : 0 < repeatedInputRadius u := Real.sqrt_pos.2 (by positivity)
  have h3 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h3u : u^2 < (Real.sqrt 3/2)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hu.2) (by linarith [hu.1] : 0 < Real.sqrt 3/2+u)]
  exact ⟨hpos,by nlinarith [repeatedInputRadius_sq u]⟩

theorem repeatedInputLambda_pos {u : ℝ} (hu : RepeatedParameter u) (k : Fin 3) :
    0 < repeatedInputLambda k u :=
  chartEigenvalues_pos (by norm_num) (repeatedInputRadius_range hu).1 (repeatedInputRadius_range hu).2 k

theorem repeatedInputLambda_analyticAt (k : Fin 3) (u : ℝ) :
    AnalyticAt ℝ (repeatedInputLambda k) u := by
  have hr : AnalyticAt ℝ repeatedInputRadius u :=
    AnalyticAt.comp (f := fun t : ℝ => t^2+(1/2)^2) (x := u)
      (realSqrt_analyticAt_of_pos (by positivity)) ((analyticAt_id.pow 2).add analyticAt_const)
  rcases chartFinThree k with rfl|rfl|rfl
  · exact (analyticAt_const.add hr).div_const
  · have hOne : AnalyticAt ℝ (fun _ : ℝ => (1 : ℝ)) u := analyticAt_const
    have h := (hOne.sub hr).div_const (c := 2*(1+(1/4 : ℝ)))
    change AnalyticAt ℝ (fun t : ℝ => (1-repeatedInputRadius t)/(2*(1+(1/4 : ℝ)))) u
    exact h
  · change AnalyticAt ℝ (fun _ : ℝ => (1/4 : ℝ)/(2*(1+1/4))) u
    exact analyticAt_const

end Vienna08
