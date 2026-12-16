module
public import Vienna08.LowRankSchmidtScalar
public import Vienna08.PPTRegularization

@[expose] public section

open Matrix Set Filter
open scoped ComplexOrder Topology

namespace Vienna08
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

noncomputable def lowRankSchmidtVec (a b : ℝ) (i : Basis) : ℂ :=
  if i = (0,0) then (Real.sqrt a : ℂ) else if i = (1,1) then (Real.sqrt b : ℂ) else 0

noncomputable def lowRankSchmidtPure (a b : ℝ) : Operator :=
  Matrix.vecMulVec (lowRankSchmidtVec a b) (star (lowRankSchmidtVec a b))

noncomputable def lowRankSchmidtSpectrum (a b : ℝ) (i : Basis) : ℝ :=
  if i = (0,0) then a else if i = (1,1) then b else 0

noncomputable def lowRankSchmidtDiagonal (a b : ℝ) : Operator :=
  diagonal (fun i => (lowRankSchmidtSpectrum a b i : ℂ))

theorem lowRankSchmidtPure_psd (a b : ℝ) : (lowRankSchmidtPure a b).PosSemidef := by
  unfold lowRankSchmidtPure
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem lowRankSchmidtDiagonal_ppt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) : isPPT (lowRankSchmidtDiagonal a b) := by
  let D := lowRankSchmidtDiagonal a b
  have hp : D.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    have h : 0 ≤ lowRankSchmidtSpectrum a b i := by
      unfold lowRankSchmidtSpectrum
      split_ifs <;> first | assumption | exact le_rfl
    exact_mod_cast h
  have ht : D.trace = 1 := by
    change (∑ i : Basis, D i i) = 1
    simp only [D,lowRankSchmidtDiagonal,Matrix.diagonal_apply_eq]
    norm_num [Basis,Qubit,Fintype.sum_prod_type,Fin.sum_univ_two,lowRankSchmidtSpectrum]
    exact_mod_cast hab
  have hpt : partialTranspose D = D := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h₁ : i = k <;> by_cases h₂ : j = l <;>
      simp [D,partialTranspose,lowRankSchmidtDiagonal,Matrix.diagonal_apply,
        Prod.mk.injEq,h₁,h₂,eq_comm]
  refine ⟨⟨positiveSemidefinite_iff_matrix.mpr hp,ht⟩,?_⟩
  rw [hpt]
  exact positiveSemidefinite_iff_matrix.mpr hp

theorem lowRankSchmidtPure_trace_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (V : Operator) :
    (lowRankSchmidtPure a b * V).trace.re =
      a * (V (0,0) (0,0)).re + b * (V (1,1) (1,1)).re +
      Real.sqrt (a*b) * ((V (0,0) (1,1)).re + (V (1,1) (0,0)).re) := by
  have ha' := Real.mul_self_sqrt ha
  have hb' := Real.mul_self_sqrt hb
  simp only [Matrix.trace,Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  norm_num [Basis,Qubit,Fintype.sum_prod_type,Fin.sum_univ_two,lowRankSchmidtPure,
    Matrix.vecMulVec,lowRankSchmidtVec,Pi.star_apply, Complex.star_def, Complex.mul_re,
    Complex.mul_im, Real.sqrt_mul ha]
  nlinarith only [ha',hb',show
    Real.sqrt a * (Real.sqrt a * (V (0,0) (0,0)).re) = a * (V (0,0) (0,0)).re by rw [← mul_assoc,ha'],
    show Real.sqrt b * (Real.sqrt b * (V (1,1) (1,1)).re) =
      b * (V (1,1) (1,1)).re by rw [← mul_assoc,hb']]

theorem lowRankSchmidtLogDivDiff_symm (a b : ℝ) :
    scalarLogDivDiff a b = scalarLogDivDiff b a := by
  by_cases hab : a = b
  · subst b; rfl
  · simp only [scalarLogDivDiff,ite_eq_right hab,ite_eq_right (Ne.symm hab)]
    rw [← neg_sub (Real.log a) (Real.log b), ← neg_sub a b, neg_div_neg_eq]

theorem lowRankSchmidt_trace_dLog_diagonal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : Basis → ℝ) (hs : ∀ i, 0 < s i) (V : Operator) :
    (lowRankSchmidtPure a b * dLog (diagonal fun i => (s i : ℂ)) V).trace.re =
      (a / s (0,0)) * (V (0,0) (0,0)).re +
      (b / s (1,1)) * (V (1,1) (1,1)).re +
      (Real.sqrt (a*b) * scalarLogDivDiff (s (0,0)) (s (1,1))) *
        ((V (0,0) (1,1)).re + (V (1,1) (0,0)).re) := by
  rw [lowRankSchmidtPure_trace_mul ha hb, dLog_diagonal s hs]
  simp only [spectralDividedDifference, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  have hs0 (x : ℝ) : scalarLogDivDiff x x = x⁻¹ := by simp [scalarLogDivDiff]
  rw [hs0,hs0,lowRankSchmidtLogDivDiff_symm (s (1,1)) (s (0,0))]
  simp only [div_eq_mul_inv]
  ring

theorem lowRankSchmidt_entropy_diagonal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {q : Coord} (s : Basis → ℝ) (hs : ∀ i, 0 < s i)
    (hA : affineState pauliBasis q = diagonal (fun i => (s i : ℂ))) :
    entropyObjective (lowRankSchmidtPure a b) q =
      -a * Real.log (s (0,0)) - b * Real.log (s (1,1)) := by
  unfold entropyObjective traceLog
  rw [hA, resolventLog_diagonal s hs, lowRankSchmidtPure_trace_mul ha hb]
  have h01 : ((0,0):Basis) ≠ (1,1) := by decide
  simp only [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_ne _ h01,
    Matrix.diagonal_apply_ne _ (Ne.symm h01),Complex.zero_re,Complex.ofReal_re,
    add_zero,mul_zero]
  ring

#print axioms lowRankSchmidt_trace_dLog_diagonal
#print axioms lowRankSchmidt_entropy_diagonal
end Vienna08
