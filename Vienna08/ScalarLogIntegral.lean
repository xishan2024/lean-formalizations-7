module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Set
open scoped Interval

namespace Vienna08

theorem scalarLogSegment_pos {s u : ℝ} (hs : 0 < s)
    (hu : u ∈ Icc (0 : ℝ) 1) : 0 < 1 - u + u * s := by
  rcases lt_or_eq_of_le hu.2 with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg hu.1 hs.le)
  · simpa [h] using hs

theorem scalar_log_integral {s : ℝ} (hs : 0 < s) :
    (∫ u in (0 : ℝ)..1, (s - 1) / (1 - u + u * s)) = Real.log s := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have d (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun x : ℝ => Real.log (1 - x + x * s))
        ((s - 1) / (1 - u + u * s)) u := by
    have hp := scalarLogSegment_pos hs ((uIcc_of_le h01) ▸ hu)
    have hd : HasDerivAt (fun x : ℝ => 1 - x + x * s) (s - 1) u := by
      have he : (fun x : ℝ => 1 - x + x * s) =
          (fun x : ℝ => 1 + (s - 1) * x) := by
        funext x
        ring
      rw [he]
      change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) + fun x => (s - 1) * x) (s - 1) u
      simpa only [id_eq, one_mul, mul_one, zero_add] using
        (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).const_mul (s - 1))
    exact hd.log (ne_of_gt hp)
  have hc : ContinuousOn (fun u : ℝ => (s - 1) / (1 - u + u * s)) (uIcc (0 : ℝ) 1) := by
    refine continuousOn_const.div ?_ (fun u hu => ne_of_gt
      (scalarLogSegment_pos hs ((uIcc_of_le h01) ▸ hu)))
    exact (((continuous_const.sub continuous_id).add
      (continuous_id.mul continuous_const)) : Continuous (fun u : ℝ => 1 - u + u * s)).continuousOn
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt d hc.intervalIntegrable

end Vienna08
