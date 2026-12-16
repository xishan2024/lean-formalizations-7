module

public import Vienna08.DomainCenter
public import Vienna08.MatrixPositivity
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

open scoped BigOperators ComplexOrder Matrix.Norms.Operator Topology
open Filter

namespace Vienna08

noncomputable def mixWithCenter (t : ℝ) (A : Operator) : Operator :=
  (1 - t) • A + t • maximallyMixed

theorem mixed_trace : (∑ i, maximallyMixed i i) = 1 := by
  change (∑ i : Basis, (if i = i then (1 : ℂ) / 4 else 0)) = 1
  simp

theorem partialTranspose_mixWithCenter (t : ℝ) (A : Operator) :
    partialTranspose (mixWithCenter t A) = mixWithCenter t (partialTranspose A) := by
  ext i j
  change ((1 - t) • partialTranspose A + t • partialTranspose maximallyMixed) i j = _
  rw [partiallyTransposed_mixed]
  rfl

theorem mixWithCenter_positiveDefinite {A : Operator} (hA : positiveSemidefinite A)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : positiveDefinite (mixWithCenter t A) := by
  apply positiveDefinite_iff_matrix.mpr
  have hS : ((1 - t) • A).PosSemidef :=
    (positiveSemidefinite_iff_matrix.mp hA).smul (sub_nonneg.mpr ht1)
  have hP : (t • maximallyMixed).PosDef :=
    (positiveDefinite_iff_matrix.mp mixed_positiveDefinite).smul ht0
  simpa only [mixWithCenter, add_comm] using hP.add_posSemidef hS

theorem mixWithCenter_strictPPT {A : Operator} (hA : isPPT A)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : isStrictPPT (mixWithCenter t A) := by
  refine ⟨?_, mixWithCenter_positiveDefinite hA.1.1 ht0 ht1, ?_⟩
  · unfold mixWithCenter
    simp only [Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib,
      ← Finset.smul_sum, hA.1.2, mixed_trace, ← add_smul, sub_add_cancel, one_smul]
  · rw [partialTranspose_mixWithCenter]
    exact mixWithCenter_positiveDefinite hA.2 ht0 ht1

theorem continuous_mixWithCenter (A : Operator) : Continuous (fun t => mixWithCenter t A) := by
  unfold mixWithCenter
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem ppt_mem_closure_strictPPT {A : Operator} (hA : isPPT A) :
    A ∈ closure {S | isStrictPPT S} := by
  have ht : Tendsto (fun t => mixWithCenter t A) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    have hc : ContinuousAt (fun t => mixWithCenter t A) (0 : ℝ) :=
      (continuous_mixWithCenter A).continuousAt
    have h := hc.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa [mixWithCenter] using h
  apply mem_closure_of_tendsto ht
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hpos, hlt] with t h0 h1
  exact mixWithCenter_strictPPT hA h0 h1.le

end Vienna08
