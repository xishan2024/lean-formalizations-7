module
public import Vienna08.SimpleOptimizerChart
public import Vienna08.RepeatedTraceFormula

@[expose] public section

open Matrix
open scoped Matrix

namespace Vienna08

noncomputable def unequalOddProjector (k : Qubit) : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal (fun j => if j=k then 1 else 0)

noncomputable def unequalOrderedProjectors (a b : ℂ) (k : Fin 4) : ChartOrderedOperator :=
  if k=0 then Matrix.fromBlocks (blochPlus a b) 0 0 0
  else if k=1 then Matrix.fromBlocks (blochPlus (-a) (-b)) 0 0 0
  else if k=2 then Matrix.fromBlocks 0 0 0 (unequalOddProjector 0)
  else Matrix.fromBlocks 0 0 0 (unequalOddProjector 1)

noncomputable def unequalProjectors (a b : ℂ) (k : Fin 4) : Operator :=
  chartOrder.symm (unequalOrderedProjectors a b k)

theorem unequalOddProjectors_sum : unequalOddProjector 0 + unequalOddProjector 1 = 1 := by
  ext i j
  rcases qubitZeroOrOne i with rfl|rfl <;> rcases qubitZeroOrOne j with rfl|rfl <;>
    norm_num [unequalOddProjector,Matrix.diagonal_apply,Matrix.add_apply,Matrix.one_apply]

theorem unequalOddProjector_mul (i j : Qubit) :
    unequalOddProjector i * unequalOddProjector j = if i=j then unequalOddProjector i else 0 := by
  ext k l
  rcases qubitZeroOrOne i with rfl|rfl <;> rcases qubitZeroOrOne j with rfl|rfl <;>
    rcases qubitZeroOrOne k with rfl|rfl <;> rcases qubitZeroOrOne l with rfl|rfl <;>
    norm_num [unequalOddProjector,Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_two]

theorem unequalOrderedProjectors_sum (a b : ℂ) :
    ∑ k, unequalOrderedProjectors a b k = 1 := by
  rw [Fin.sum_univ_four]
  norm_num [unequalOrderedProjectors,Matrix.fromBlocks_add,blochPlus_complement,
    unequalOddProjectors_sum,Matrix.fromBlocks_one]

theorem fin_four_cases (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by fin_cases i <;> decide

theorem unequalOrderedProjectors_mul {a b : ℂ} (h : a^2+b^2=1) (i j : Fin 4) :
    unequalOrderedProjectors a b i * unequalOrderedProjectors a b j =
      if i=j then unequalOrderedProjectors a b i else 0 := by
  have hn : (-a)^2+(-b)^2=1 := by simpa [neg_sq] using h
  rcases fin_four_cases i with rfl|rfl|rfl|rfl <;> rcases fin_four_cases j with rfl|rfl|rfl|rfl <;>
    norm_num [unequalOrderedProjectors,Matrix.fromBlocks_multiply,blochPlus_idempotent h,
      blochPlus_idempotent hn,blochPlus_orthogonal h,blochPlus_orthogonal hn,
      unequalOddProjector_mul,Matrix.fromBlocks_zero]

theorem unequalProjectors_sum (a b : ℂ) :
    ∑ k, unequalProjectors a b k = 1 := by
  simp only [unequalProjectors,← map_sum,unequalOrderedProjectors_sum,map_one]

theorem unequalProjectors_mul {a b : ℂ} (h : a^2+b^2=1) (i j : Fin 4) :
    unequalProjectors a b i * unequalProjectors a b j = if i=j then unequalProjectors a b i else 0 := by
  simp only [unequalProjectors,← map_mul,unequalOrderedProjectors_mul h]
  split <;> simp_all

noncomputable def unequalChartEigenvalues (R w r : ℝ) (k : Fin 4) : ℝ :=
  (if k=0 then 1+r else if k=1 then 1-r else if k=2 then R+w else R-w)/(2*(1+R))

theorem unequalChartEigenvalues_pos {R w r : ℝ} (hw : |w|<R) (hr : 0<r) (hr1 : r<1) (k : Fin 4) :
    0 < unequalChartEigenvalues R w r k := by
  have h := abs_lt.mp hw
  have hR := (abs_nonneg w).trans_lt hw
  unfold unequalChartEigenvalues
  apply div_pos _ (by linarith)
  split <;> try linarith
  split <;> try linarith
  split <;> linarith

theorem unequalChartDensity_projectorSum (R w x s r : ℝ) (hr : r ≠ 0) :
    rho R w x s =
      ∑ k, unequalChartEigenvalues R w r k • unequalProjectors (s/r : ℝ) (x/r : ℝ) k := by
  let phi := chartOrder
  apply phi.injective
  rw [map_sum]
  simp only [map_smul,show ∀ k, phi (unequalProjectors (s/r : ℝ) (x/r : ℝ) k) =
    unequalOrderedProjectors (s/r : ℝ) (x/r : ℝ) k by
      intro k
      exact AlgEquiv.apply_symm_apply chartOrder _]
  rw [Fin.sum_univ_four]
  ext (i|i) (j|j) <;>
    rcases qubitZeroOrOne i with rfl|rfl <;> rcases qubitZeroOrOne j with rfl|rfl
  all_goals
    norm_num [phi,chartOrder,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,Matrix.submatrix_apply,
      evenOddBasis,unequalChartEigenvalues,unequalOrderedProjectors,unequalOddProjector,blochPlus,
      rho,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
  all_goals
    try field_simp [hr]
    try ring

theorem unequalDensity_resolventLog_spectral {R w x s r : ℝ}
    (hw : |w|<R) (hr : 0<r) (hr1 : r<1) (hsq : s^2+x^2=r^2) :
    resolventLog (rho R w x s) =
      ∑ k, Real.log (unequalChartEigenvalues R w r k) • unequalProjectors (s/r : ℝ) (x/r : ℝ) k := by
  have h : (((s/r : ℝ) : ℂ))^2 + (((x/r : ℝ) : ℂ))^2 = 1 := by
    exact_mod_cast (show (s/r)^2+(x/r)^2=1 by
      rw [div_pow,div_pow,← add_div,hsq,div_self (pow_ne_zero _ hr.ne')])
  rw [unequalChartDensity_projectorSum R w x s r hr.ne']
  exact resolventLog_projectorSum _ (unequalProjectors_sum _ _)
    (unequalProjectors_mul h) _ (unequalChartEigenvalues_pos hw hr hr1)

noncomputable def unequalChartWeights (p δ v u a b : ℝ) (k : Fin 4) : ℝ :=
  (if k=0 then 1+u*a+v*b else if k=1 then 1-u*a-v*b else if k=2 then p+δ else p-δ)/(2*(1+p))

theorem unequalProjectors_entry (a b : ℂ) (k : Fin 4) (i j : Basis) :
    unequalProjectors a b k i j = unequalOrderedProjectors a b k (evenOddBasis i) (evenOddBasis j) := by
  unfold unequalProjectors chartOrder
  rw [Matrix.symm_reindexAlgEquiv,Matrix.coe_reindexAlgEquiv]
  rfl

theorem unequal_trace_projector (p δ v u a b : ℝ) (k : Fin 4) :
    (rho p δ v u * unequalProjectors (a : ℂ) (b : ℂ) k).trace.re =
      unequalChartWeights p δ v u a b k := by
  unfold Matrix.trace
  simp only [Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    unequalProjectors_entry,Complex.add_re]
  rcases fin_four_cases k with rfl|rfl|rfl|rfl <;>
    norm_num [unequalOrderedProjectors,unequalOddProjector,evenOddBasis,blochPlus,rho,
      unequalChartWeights,Matrix.one_apply] <;>
    simp only [← Complex.ofReal_sub,← Complex.ofReal_add,← Complex.ofReal_mul,
      ← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_ofNat,Complex.ofReal_re] <;> ring

theorem unequal_traceLog_weighted {p δ v u R w x s r : ℝ}
    (hw : |w|<R) (hr : 0<r) (hr1 : r<1) (hsq : s^2+x^2=r^2) :
    traceLog (rho p δ v u) (rho R w x s) =
      ∑ k, Real.log (unequalChartEigenvalues R w r k) *
        unequalChartWeights p δ v u (s/r) (x/r) k := by
  unfold traceLog
  rw [unequalDensity_resolventLog_spectral hw hr hr1 hsq,Finset.mul_sum,Matrix.trace_sum]
  simp only [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,unequal_trace_projector]

end Vienna08
