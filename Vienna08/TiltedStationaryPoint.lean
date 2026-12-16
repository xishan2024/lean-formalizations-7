module

public import Vienna08.TiltedStrictConvexity

@[expose] public section

open Matrix Set
open scoped BigOperators ComplexOrder Topology

namespace Vienna08

noncomputable def tiltedDirectional (ρ : Operator) (t : ℝ) (q v : Coord) : ℝ :=
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v;
  -(dLog A V).trace.re - (dLog (partialTranspose A) (partialTranspose V)).trace.re -
    t * (ρ * dLog A V).trace.re

theorem tiltedObjective_isMinOn_of_stationary {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {y q : Coord} (hq : q ∈ strictDomain pauliBasis)
    (h : ∀ v : Coord, tiltedDirectional ρ t q v = dot y v) :
    IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) q := by
  intro r hr
  let g : ℝ →ᵃ[ℝ] Coord := AffineMap.lineMap q r
  have hg0 : g 0 = q := AffineMap.lineMap_apply_zero q r
  have hg1 : g 1 = r := AffineMap.lineMap_apply_one q r
  have hc := (tiltedObjective_strictConvex hρ ht y).convexOn
  have hm : MapsTo g (Icc (0 : ℝ) 1) (strictDomain pauliBasis) := by
    simpa only [g, mapsTo_iff_image_subset, ← segment_eq_image_lineMap]
      using hc.1.segment_subset hq hr
  have hv := (hc.comp_affineMap g).subset hm (convex_Icc (0 : ℝ) 1)
  have hline (s : ℝ) : g s = q + s • (r - q) := by
    change AffineMap.lineMap q r s = q + s • (r - q)
    rw [AffineMap.lineMap_apply]
    exact add_comm (s • (r - q)) q
  have hd : HasDerivAt (tiltedObjective ρ t y ∘ g) 0 (0 : ℝ) := by
    have hd' := hasDerivAt_tiltedObjective_line (ρ := ρ) (t := t) (y := y) hq (r - q)
    have hzero : (-(dLog (affineState pauliBasis q) (chartDirection pauliBasis (r - q))).trace.re +
        -(dLog (partialTranspose (affineState pauliBasis q))
          (partialTranspose (chartDirection pauliBasis (r - q)))).trace.re +
        t * -(ρ * dLog (affineState pauliBasis q) (chartDirection pauliBasis (r - q))).trace.re -
        dot y (r - q)) = 0 := by
      have h' := h (r - q)
      dsimp [tiltedDirectional] at h'
      linarith
    dsimp at hd'
    rw [hzero] at hd'
    exact hd'.congr_of_eventuallyEq (.of_forall fun s => by
      change tiltedObjective ρ t y (g s) = tiltedObjective ρ t y (q + s • (r - q))
      rw [hline])
  have hsl := hv.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) (show (0 : ℝ) < 1 by norm_num) hd
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, hg0, hg1, sub_zero, div_one] at hsl
  exact sub_nonneg.mp hsl

theorem exists_unique_tilted_stationaryPoint {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (y : Coord) :
    ∃! q : Coord, q ∈ strictDomain pauliBasis ∧
      ∀ v : Coord, tiltedDirectional ρ t q v = dot y v := by
  obtain ⟨q, ⟨hq, hmin⟩, hu⟩ := exists_unique_tiltedObjective_minimizer hρ ht y
  refine ⟨q, ⟨hq, fun v => tiltedObjective_stationary hq hmin v⟩, ?_⟩
  intro r hr
  exact hu r ⟨hr.1, tiltedObjective_isMinOn_of_stationary hρ ht hr.1 hr.2⟩

noncomputable def tiltedGradient (ρ : Operator) (t : ℝ) (q : Coord) : Coord :=
  fun i => tiltedDirectional ρ t q (Pi.single i 1)

theorem dot_single_one (y : Coord) (i : Fin 15) :
    dot y (Pi.single i 1) = y i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · simp

theorem tiltedGradient_surjective {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    Function.Surjective (fun q : strictDomain pauliBasis => tiltedGradient ρ t q.1) := by
  intro y
  obtain ⟨q, ⟨hq, hq'⟩, _⟩ := exists_unique_tilted_stationaryPoint hρ ht y
  refine ⟨⟨q, hq⟩, ?_⟩
  funext i
  exact (hq' (Pi.single i 1)).trans (dot_single_one y i)

end Vienna08
