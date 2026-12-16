module

public import Vienna08.EntropyFiniteMinimum
public import Vienna08.InitialMinimizerSymmetry

@[expose] public section

open Set Filter Matrix
open scoped Topology ComplexOrder

namespace Vienna08

/-- The actual inverse-gradient path on nonnegative times. The extension to
negative times is only for the `atTop` filter on the real line. -/
noncomputable def inverseTiltedPath {ρ : Operator} (hρ : ρ.PosSemidef)
    (y : Coord) (t : ℝ) : Coord :=
  if ht : 0 ≤ t then (tiltedGradientInverse hρ ht y).1 else 0

theorem inverseTiltedPath_min {ρ : Operator} (hρ : ρ.PosSemidef) (y : Coord)
    (t : ℝ) (ht : 0 ≤ t) :
    inverseTiltedPath hρ y t ∈ strictDomain pauliBasis ∧
      IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) (inverseTiltedPath hρ y t) := by
  simpa only [inverseTiltedPath, dite_eq_left ht] using
    And.intro (tiltedGradientInverse hρ ht y).2 (tiltedGradientInverse_isMinOn hρ ht y)

/-- For full-rank inputs the inverse-gradient path converges to the same unique
PPT optimizer for every fixed tilt. -/
theorem inverseTiltedPath_tendsto_pptMinimizer {ρ : Operator} (hρ : ρ.PosDef) :
    ∃ q ∈ pptPauliDomain,
      IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q ∧
      ∀ y : Coord, Tendsto (inverseTiltedPath hρ.posSemidef y) atTop (𝓝 q) := by
  obtain ⟨q, ⟨hq, hqmin⟩, hq_unique⟩ := exists_unique_entropy_minimizer hρ
  refine ⟨q, hq, hqmin, ?_⟩
  intro y
  have hsub : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  have hmin (t : ℝ) (ht : 0 < t) :=
    inverseTiltedPath_min hρ.posSemidef y t ht.le
  have hmem : ∀ᶠ t : ℝ in atTop, inverseTiltedPath hρ.posSemidef y t ∈ pptPauliDomain :=
    (eventually_gt_atTop 0).mono fun t ht => hsub (hmin t ht).1
  apply pptPauliDomain_compact.tendsto_nhds_of_unique_mapClusterPt hmem
  intro z hz hc
  exact hq_unique z ⟨hz, tilted_cluster_minimizes_ppt_entropy hρ.posSemidef y _ hmin hz hc⟩

end Vienna08
