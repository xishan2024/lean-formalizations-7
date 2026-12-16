module
public import Vienna08.RepeatedOptimizerChart
public import Vienna08.LogProjectorSum
@[expose] public section
open Matrix Set
open scoped ComplexOrder Interval
namespace Vienna08
set_option maxHeartbeats 1600000

noncomputable def blochPlus (a b : ℂ) : Matrix Qubit Qubit ℂ :=
  fun i j => if i = j then (if i = 0 then (1+a)/2 else (1-a)/2) else b/2

theorem qubitZeroOrOne (i : Qubit) : i=0 ∨ i=1 := by fin_cases i <;> decide

theorem blochPlus_idempotent {a b : ℂ} (h : a^2+b^2=1) :
    blochPlus a b * blochPlus a b = blochPlus a b := by
  ext i j
  rcases qubitZeroOrOne i with rfl|rfl <;> rcases qubitZeroOrOne j with rfl|rfl <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, blochPlus] <;>
    first | (ring; done) | linear_combination h / 4

theorem blochPlus_complement (a b : ℂ) :
    blochPlus a b + blochPlus (-a) (-b) = 1 := by
  ext i j
  rcases qubitZeroOrOne i with rfl|rfl <;> rcases qubitZeroOrOne j with rfl|rfl <;>
    norm_num [Matrix.one_apply, Matrix.add_apply,blochPlus] <;> ring

theorem blochPlus_orthogonal {a b : ℂ} (h : a^2+b^2=1) :
    blochPlus a b * blochPlus (-a) (-b)=0 ∧
      blochPlus (-a) (-b) * blochPlus a b=0 := by
  have he : blochPlus (-a) (-b) = 1 - blochPlus a b := by
    have := blochPlus_complement a b
    abel_nf at this ⊢
    rw [← this]
    abel
  rw [he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,
    blochPlus_idempotent h,sub_self]
  trivial

abbrev ChartOrderedOperator := Matrix (Sum Qubit Qubit) (Sum Qubit Qubit) ℂ
noncomputable def chartOrder : Operator ≃ₐ[ℝ] ChartOrderedOperator :=
  Matrix.reindexAlgEquiv ℝ ℂ evenOddBasis

noncomputable def twoChartProjectors (a b : ℂ) (k : Fin 3) : ChartOrderedOperator :=
  if k = 0 then Matrix.fromBlocks (blochPlus a b) 0 0 0
  else if k = 1 then Matrix.fromBlocks (blochPlus (-a) (-b)) 0 0 0
  else Matrix.fromBlocks 0 0 0 1

theorem chartFinThree (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide

theorem twoChartProjectors_sum (a b : ℂ) : ∑ k, twoChartProjectors a b k = 1 := by
  rw [Fin.sum_univ_three]
  simp only [twoChartProjectors, Fin.isValue, ite_true, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false,
    Matrix.fromBlocks_add, add_zero, zero_add, blochPlus_complement, Matrix.fromBlocks_one]

theorem twoChartProjectors_mul {a b : ℂ} (h : a^2+b^2=1) (i j : Fin 3) :
    twoChartProjectors a b i * twoChartProjectors a b j =
      if i=j then twoChartProjectors a b i else 0 := by
  have hn : (-a)^2+(-b)^2=1 := by simpa using h
  rcases chartFinThree i with rfl|rfl|rfl <;>
    rcases chartFinThree j with rfl|rfl|rfl <;>
    norm_num [twoChartProjectors,Matrix.fromBlocks_multiply,blochPlus_idempotent h,
      blochPlus_idempotent hn,(blochPlus_orthogonal h).1,(blochPlus_orthogonal h).2,
      Matrix.fromBlocks_zero]

noncomputable def actualChartProjectors (a b : ℂ) (k : Fin 3) : Operator :=
  chartOrder.symm (twoChartProjectors a b k)

theorem actualChartProjectors_sum (a b : ℂ) : ∑ k, actualChartProjectors a b k = 1 := by
  rw [← map_one chartOrder.symm, ← twoChartProjectors_sum a b, map_sum]
  rfl

theorem actualChartProjectors_mul {a b : ℂ} (h : a^2+b^2=1) (i j : Fin 3) :
    actualChartProjectors a b i * actualChartProjectors a b j =
      if i=j then actualChartProjectors a b i else 0 := by
  unfold actualChartProjectors
  rw [← map_mul,twoChartProjectors_mul h]
  split <;> simp

noncomputable def chartEigenvalues (x r : ℝ) (k : Fin 3) : ℝ :=
  (if k=0 then 1+r else if k=1 then 1-r else x) / (2*(1+x))

theorem chartEigenvalues_pos {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hr1 : r < 1)
    (k : Fin 3) : 0 < chartEigenvalues x r k := by
  unfold chartEigenvalues
  apply div_pos _ (by linarith)
  split
  · linarith
  · split <;> linarith

theorem chartDensity_projectorSum (x s r : ℝ) (hr : r ≠ 0) :
    rho x 0 x s =
      ∑ k, chartEigenvalues x r k • actualChartProjectors (s/r : ℝ) (x/r : ℝ) k := by
  let phi := chartOrder
  apply phi.injective
  rw [map_sum]
  simp only [map_smul,show ∀ k, phi (actualChartProjectors (s/r : ℝ) (x/r : ℝ) k) =
    twoChartProjectors (s/r : ℝ) (x/r : ℝ) k by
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

theorem repeatedDensity_resolventLog_spectral {x s r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hr1 : r < 1) (hsq : s^2+x^2 = r^2) :
    resolventLog (rho x 0 x s) =
      ∑ k, Real.log (chartEigenvalues x r k) • actualChartProjectors (s/r : ℝ) (x/r : ℝ) k := by
  have h : (((s/r : ℝ) : ℂ))^2 + (((x/r : ℝ) : ℂ))^2 = 1 := by
    exact_mod_cast (show (s/r)^2+(x/r)^2=1 by
      rw [div_pow,div_pow,← add_div,hsq,div_self (pow_ne_zero _ hr.ne')])
  rw [chartDensity_projectorSum x s r hr.ne']
  exact resolventLog_projectorSum _ (actualChartProjectors_sum _ _)
    (actualChartProjectors_mul h) _ (chartEigenvalues_pos hx hr hr1)

end Vienna08
