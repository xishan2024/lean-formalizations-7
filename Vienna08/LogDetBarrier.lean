module

public import Vienna08.HessianDifferentiation

@[expose] public section

open scoped ComplexOrder Matrix.Norms.Operator Topology
open Matrix Filter

namespace Vienna08

/-- The real log determinant on the positive definite cone. -/
noncomputable def logDet (A : Operator) : ℝ := Real.log A.det.re

theorem trace_log_eq_logDet {A : Operator} (hA : A.PosDef) :
    traceLog 1 A = logDet A := by
  let ev := hA.isHermitian.eigenvalues
  let U := hA.isHermitian.eigenvectorUnitary
  have hc : hA.isHermitian.cfc Real.log =
      Unitary.conjStarAlgAut ℂ Operator U (Matrix.diagonal fun i => (Real.log (ev i) : ℂ)) := rfl
  unfold traceLog logDet
  rw [one_mul, resolventLog_eq_cfc hA, hc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  change (∑ i : Basis, (Real.log (ev i) : ℂ)).re =
    Real.log (∏ i : Basis, (ev i : ℂ)).re
  rw [← Complex.ofReal_prod Finset.univ ev, Complex.ofReal_re, Real.log_prod]
  · simp only [Complex.re_sum, Complex.ofReal_re, ev]
  · exact fun i _ => (hA.eigenvalues_pos i).ne'

theorem hasDerivAt_negLogDet_line {A V : Operator} (hA : A.PosDef)
    (hline : ∀ᶠ t : ℝ in 𝓝 0, (A + t • V).PosDef) :
    HasDerivAt (fun t : ℝ => -logDet (A + t • V)) (-(dLog A V).trace.re) 0 := by
  have hd := (hasDerivAt_traceLog hA (1 : Operator) V).neg
  rw [one_mul] at hd
  exact hd.congr_of_eventuallyEq (hline.mono fun t ht => congrArg Neg.neg (trace_log_eq_logDet ht).symm)

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_deriv_negLogDet_line {A V : Operator} (hA : A.PosDef)
    (hline : ∀ᶠ t : ℝ in 𝓝 0, (A + t • V).PosDef) :
    HasDerivAt (deriv (fun t : ℝ => -logDet (A + t • V)))
      (traceLogCurvature 1 A V) 0 := by
  apply (hasDerivAt_deriv_negTraceLog_line (ρ := (1 : Operator)) hA hline).congr_of_eventuallyEq
  filter_upwards [eventually_eventually_nhds.mpr hline] with t ht
  exact Filter.EventuallyEq.deriv_eq (ht.mono fun s hs =>
    congrArg Neg.neg (trace_log_eq_logDet hs).symm)

theorem deriv_deriv_negLogDet_pos {A V : Operator} (hA : A.PosDef)
    (hline : ∀ᶠ t : ℝ in 𝓝 0, (A + t • V).PosDef) (hV : V.IsHermitian) (hv : V ≠ 0) :
    0 < deriv (deriv (fun t : ℝ => -logDet (A + t • V))) 0 := by
  rw [(hasDerivAt_deriv_negLogDet_line hA hline).deriv]
  exact traceLogCurvature_pos Matrix.PosDef.one hA hV hv

end Vienna08
