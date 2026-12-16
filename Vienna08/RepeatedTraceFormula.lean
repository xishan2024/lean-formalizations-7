module
public import Vienna08.RepeatedSpectralLog
@[expose] public section
open Matrix Set
open scoped ComplexOrder Interval
namespace Vienna08
set_option maxHeartbeats 1000000

theorem actualChartProjectors_entry (a b : ℂ) (k : Fin 3) (i j : Basis) :
    actualChartProjectors a b k i j = twoChartProjectors a b k (evenOddBasis i) (evenOddBasis j) := by
  unfold actualChartProjectors chartOrder
  rw [Matrix.symm_reindexAlgEquiv, Matrix.coe_reindexAlgEquiv]
  rfl

noncomputable def chartWeights (p v u a b : ℝ) (k : Fin 3) : ℝ :=
  (if k=0 then 1+u*a+v*b else if k=1 then 1-u*a-v*b else 2*p)/(2*(1+p))

theorem repeated_trace_projector (p v u a b : ℝ) (k : Fin 3) :
    (rho p 0 v u * actualChartProjectors (a : ℂ) (b : ℂ) k).trace.re =
      chartWeights p v u a b k := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    actualChartProjectors_entry, Complex.add_re]
  rcases chartFinThree k with rfl|rfl|rfl <;>
    norm_num [twoChartProjectors, evenOddBasis, blochPlus, rho, chartWeights, Matrix.one_apply] <;>
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_one,
      ← Complex.ofReal_ofNat, Complex.ofReal_re] <;> ring

noncomputable def repeatedLogH (r : ℝ) : ℝ :=
  (Real.log (1+r) - Real.log (1-r))/(2*r)

noncomputable def repeatedScalarL (p v u x s r : ℝ) : ℝ :=
  (1/2)*Real.log (1-r^2) + (v*x+u*s)*repeatedLogH r + p*Real.log x -
    (1+p)*Real.log (1+x)

theorem repeated_traceLog_explicit {p v u x s r : ℝ}
    (hp : -1 < p) (hx : 0 < x) (hr : 0 < r) (hr1 : r < 1)
    (hsq : s^2+x^2 = r^2) :
    traceLog (rho p 0 v u) (rho x 0 x s) =
      -Real.log 2 + repeatedScalarL p v u x s r / (1+p) := by
  unfold traceLog
  rw [repeatedDensity_resolventLog_spectral hx hr hr1 hsq, Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
  -- Take real parts after using real-linearity of the finite trace sum.
  rw [Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,repeated_trace_projector]
  rw [Fin.sum_univ_three]
  have hx₁ : (1+x) ≠ 0 := by positivity
  have hden : 2*(1+x) ≠ 0 := by positivity
  have hrp : 1+r ≠ 0 := by positivity
  have hrm : 1-r ≠ 0 := by linarith
  have hlogs : Real.log (1-r^2) = Real.log (1+r)+Real.log (1-r) := by
    rw [show 1-r^2=(1+r)*(1-r) by ring, Real.log_mul hrp hrm]
  simp only [chartEigenvalues,chartWeights,Fin.isValue,ite_true,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide,ite_false]
  rw [Real.log_div hrp hden, Real.log_div hrm hden, Real.log_div hx.ne' hden,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx₁, repeatedScalarL,hlogs,repeatedLogH]
  field_simp [hr.ne', show 1+p ≠ 0 by linarith]
  ring

end Vienna08
