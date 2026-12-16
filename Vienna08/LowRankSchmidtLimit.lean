module
public import Vienna08.LowRankSchmidtTangent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

open Matrix Set Filter
open scoped ComplexOrder Topology

namespace Vienna08
set_option maxRecDepth 3000
set_option maxHeartbeats 650000

theorem lowRankSchmidt_pure_trace {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) : (lowRankSchmidtPure a b).trace = 1 := by
  have hf := lowRankSchmidtPure_trace_mul ha hb (1 : Operator)
  have h' : (lowRankSchmidtPure a b).trace.re = 1 := by
    norm_num [Matrix.one_apply, hab] at hf
    exact hf
  exact Complex.ext h' ((Complex.nonneg_iff.mp (lowRankSchmidtPure_psd a b).trace_nonneg).2.symm)

theorem lowRankSchmidt_entropy_lt_log_two {a b : ℝ} (hab : a+b=1) (hne : a ≠ b) :
    lowRankSchmidtEntropy a b < Real.log 2 := by
  have ha : a ≠ (2 : ℝ)⁻¹ := by
    intro he
    norm_num at he
    apply hne
    linarith only [hab,he]
  have hb : b = 1-a := by linarith only [hab]
  rw [hb]
  convert (Real.binEntropy_lt_log_two.mpr ha) using 1
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  unfold lowRankSchmidtEntropy
  ring

/-- The potential flat limit on the Schmidt support would have overlap 1/2.
The elementary scalar tangent at 1/2 and the strict binary entropy gap exclude
it without needing uniqueness or differentiability at the boundary. -/
theorem lowRankSchmidt_no_balanced_overlap_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hne : a ≠ b) (y : ℕ → Coord) (hy : ∀ n, y n ∈ initialTiltBall)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop) :
    ¬ Tendsto (fun n => (lowRankSchmidtPure a b *
      affineState pauliBasis (inverseTiltedPath (lowRankSchmidtPure_psd a b) (y n) (t n))).trace.re)
      atTop (𝓝 (1/2 : ℝ)) := by
  intro hlim
  let hρ := lowRankSchmidtPure_psd a b
  let q := fun n => inverseTiltedPath hρ (y n) (t n)
  have hs : 0 < (1/2 : ℝ) := by norm_num
  have htr := lowRankSchmidt_pure_trace ha.le hb.le hab
  have hlower (n : ℕ) : 1 - Real.log (1/2 : ℝ) -
      ((lowRankSchmidtPure a b * affineState pauliBasis (q n)).trace.re / (1/2 : ℝ)) ≤
        entropyObjective (lowRankSchmidtPure a b) (q n) :=
    entropyObjective_tangent_support_bound hρ htr
      (inverseTiltedPath_min hρ (y n) (t n) (ht n).le).1 hs
  have hupper (n : ℕ) := lowRankSchmidt_path_entropy_upper ha hb hab (y n) (hy n) (ht n)
  have H := le_of_tendsto_of_tendsto'
    ((tendsto_const_nhds (x := 1-Real.log (1/2 : ℝ))).sub (hlim.div_const (1/2)))
    ((htop.const_div_atTop (248 : ℝ)).const_add (lowRankSchmidtEntropy a b))
    (fun n => by linarith only [hlower n, hupper n])
  have hlog : Real.log (1/2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlog] at H
  norm_num at H
  exact not_le_of_gt (lowRankSchmidt_entropy_lt_log_two hab hne) H

#print axioms lowRankSchmidt_no_balanced_overlap_limit
end Vienna08
