module

public import Vienna08.TiltedLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology ComplexOrder BigOperators

namespace Vienna08

theorem initialTiltBall_compact : IsCompact initialTiltBall := by
  have hc : Continuous (fun y : Coord => dot y y) := by
    unfold dot
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const)
  apply (Metric.isBounded_closedBall (x := (0 : Coord)) (r := (1 : ℝ))).subset
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro i
  rw [Real.norm_eq_abs]
  have hh : y i * y i ≤ dot y y := by
    unfold dot
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
  change dot y y ≤ 1 at hy
  exact abs_le.mpr ⟨by nlinarith [hh.trans hy], by nlinarith [hh.trans hy]⟩

theorem initialTiltBall_volume_pos : 0 < volume initialTiltBall := by
  have h : Metric.ball (0 : Coord) (1 / 4) ⊆ initialTiltBall := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hc (i : Fin 15) : |y i| ≤ 1 / 4 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm y i).trans hy.le
    change dot y y ≤ 1
    unfold dot
    calc
      (∑ i : Fin 15, y i * y i) ≤ ∑ _i : Fin 15, (1 / 16 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨hl, hu⟩ := abs_le.mp (hc i)
        nlinarith [mul_nonneg (show 0 ≤ 1 / 4 - y i by linarith)
          (show 0 ≤ 1 / 4 + y i by linarith)]
      _ ≤ 1 := by norm_num
  exact (Metric.measure_ball_pos volume (0 : Coord) (by norm_num : (0 : ℝ) < 1 / 4)).trans_le
    (measure_mono h)

theorem inverseTiltedPath_coord_continuous {ρ : Operator} (hρ : ρ.PosSemidef)
    (t : ℝ) (i : Fin 15) :
    Continuous (fun y : Coord => inverseTiltedPath hρ y t i) := by
  by_cases ht : 0 ≤ t
  · simp only [inverseTiltedPath, dite_eq_left ht]
    exact (continuous_apply i).comp (contDiff_tiltedGradientInverse hρ ht).continuous
  · simp [inverseTiltedPath, ht, continuous_const]

/-- Coordinatewise interchange of the large-time limit and the fixed tilt-ball average
for full-rank inputs. No interchange of the time integral has been used here. -/
theorem inverseTiltedPath_coord_integral_tendsto {ρ : Operator} (hρ : ρ.PosDef) :
    ∃ q ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q ∧
      ∀ i : Fin 15,
        Tendsto (fun t : ℝ => ∫ y in initialTiltBall, inverseTiltedPath hρ.posSemidef y t i)
          atTop (𝓝 ((volume initialTiltBall).toReal * q i)) := by
  obtain ⟨q, hq, hmin, hT⟩ := inverseTiltedPath_tendsto_pptMinimizer hρ
  refine ⟨q, hq, hmin, fun i => ?_⟩
  let μ : Measure Coord := volume.restrict initialTiltBall
  have : IsFiniteMeasure μ := ⟨by
    simpa [μ] using (initialTiltBall_compact.measure_lt_top (μ := volume))⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (t : ℝ) (y : Coord) => inverseTiltedPath hρ.posSemidef y t i)
    (f := fun _ => q i) (fun _ => (8 : ℝ))
    (Eventually.of_forall fun t => (inverseTiltedPath_coord_continuous hρ.posSemidef t i).aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun t ht => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact strictDomain_coordinate_bound (inverseTiltedPath_min hρ.posSemidef y t ht).1 i)
    (integrable_const 8)
    (Eventually.of_forall fun y => (continuous_apply i).continuousAt.tendsto.comp (hT y))
  simpa [μ, integral_const, Measure.real, smul_eq_mul] using h

/-- The normalized average of the actual inverse path converges to its PPT optimizer. -/
theorem inverseTiltedPath_normalized_coord_tendsto {ρ : Operator} (hρ : ρ.PosDef) :
    ∃ q ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q ∧
      ∀ i : Fin 15,
        Tendsto (fun t : ℝ => (∫ y in initialTiltBall, inverseTiltedPath hρ.posSemidef y t i) /
          (volume initialTiltBall).toReal) atTop (𝓝 (q i)) := by
  obtain ⟨q, hq, hm, hT⟩ := inverseTiltedPath_coord_integral_tendsto hρ
  refine ⟨q, hq, hm, fun i => ?_⟩
  have hv : (volume initialTiltBall).toReal ≠ 0 :=
    (ENNReal.toReal_pos initialTiltBall_volume_pos.ne'
      (initialTiltBall_compact.measure_lt_top (μ := volume)).ne).ne'
  have htarget : (volume initialTiltBall).toReal * q i / (volume initialTiltBall).toReal = q i := by
    field_simp
  simpa only [htarget] using (hT i).div_const (volume initialTiltBall).toReal

end Vienna08
