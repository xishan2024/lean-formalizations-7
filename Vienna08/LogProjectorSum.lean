module
public import Vienna08.SpectralLogIntegral
@[expose] public section
open Matrix Set MeasureTheory
open scoped ComplexOrder Interval
namespace Vienna08
set_option maxHeartbeats 650000

theorem projectorSum_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Operator) (hP : ∀ i j, P i * P j = if i = j then P i else 0)
    (a b : ι → ℝ) :
    (∑ i, a i • P i) * (∑ i, b i • P i) = ∑ i, (a i * b i) • P i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Matrix.smul_mul,Matrix.mul_smul,hP,ite_eq_left rfl,mul_smul]
  · intro j _ hji
    simp [hP,Ne.symm hji]
  · simp

theorem resolventLog_projectorSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Operator) (hone : ∑ i, P i = 1)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0)
    (s : ι → ℝ) (hs : ∀ i, 0 < s i) :
    resolventLog (∑ i, s i • P i) = ∑ i, Real.log (s i) • P i := by
  let A : Operator := ∑ i, s i • P i
  let d := fun (u : ℝ) i => 1-u+u*s i
  let g := fun (u : ℝ) i => (s i - 1)/d u i
  have hseg (u : ℝ) : logSegment A u = ∑ i, d u i • P i := by
    unfold logSegment
    rw [← hone,Finset.smul_sum,show A = ∑ i, s i • P i from rfl,Finset.smul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [d,add_smul,mul_smul]
  have hsub : A - 1 = ∑ i, (s i - 1) • P i := by
    rw [← hone,show A = ∑ i, s i • P i from rfl,← Finset.sum_sub_distrib]
    simp only [sub_smul,one_smul]
  have hinv (u : ℝ) (hu : u ∈ Icc 0 1) :
      (logSegment A u)⁻¹ = ∑ i, (d u i)⁻¹ • P i := by
    apply Matrix.inv_eq_right_inv
    rw [hseg,projectorSum_mul P hP,← hone]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_inv_cancel₀ (scalarLogSegment_pos (hs i) hu).ne',one_smul]
  have hfun (u : ℝ) (hu : u ∈ Icc 0 1) :
      (A-1)*(logSegment A u)⁻¹ = ∑ i, g u i • P i := by
    rw [hsub,hinv u hu,projectorSum_mul P hP]
    rfl
  change resolventLog A = _
  ext i j
  unfold resolventLog
  have hi (k : ι) : IntervalIntegrable (fun u : ℝ => (g u k : ℂ) * P k i j) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    apply ContinuousOn.mul _ continuousOn_const
    apply Complex.continuous_ofReal.comp_continuousOn
    apply continuousOn_const.div
    · exact ((continuous_const.sub continuous_id).add
        (continuous_id.mul continuous_const)).continuousOn
    · intro u hu
      exact (scalarLogSegment_pos (hs k) hu).ne'
  calc
    (∫ u in (0 : ℝ)..1, ((A - 1) * (logSegment A u)⁻¹) i j) =
        ∫ u in (0 : ℝ)..1, ∑ k, (g u k : ℂ)*P k i j := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      change ((A-1)*(logSegment A u)⁻¹) i j = ∑ k, (g u k : ℂ)*P k i j
      rw [hfun u hu, Matrix.sum_apply]
      rfl
    _ = ∑ k, (Real.log (s k) : ℂ)*P k i j := by
      rw [intervalIntegral.integral_finsetSum (fun k _ => hi k)]
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,
        show (∫ u in (0 : ℝ)..1, g u k) = Real.log (s k) from scalar_log_integral (hs k)]
    _ = (∑ k, Real.log (s k) • P k) i j := by
      rw [Matrix.sum_apply]
      rfl

end Vienna08
