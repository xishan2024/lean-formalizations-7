module

public import Vienna08.TiltedOrigin
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology BigOperators ComplexOrder

namespace Vienna08

set_option maxHeartbeats 1500000
set_option maxRecDepth 2500


/-- The time-tilt inverse is continuous on the closed nonnegative half-space. -/
theorem continuousWithinAt_inverseTiltedPair_nonneg {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (y : Coord) :
    ContinuousWithinAt (fun z : ℝ × Coord => (z.1, inverseTiltedPath hρ z.2 z.1))
      {z | 0 ≤ z.1} (t,y) := by
  let q := tiltedGradientInverse hρ ht y
  let a : ℝ × Coord := (t,q.val)
  let e := tiltedTimeEquiv hρ ht q.property
  have hf : HasStrictFDerivAt (tiltedTimeMap ρ) (e : (ℝ × Coord) →L[ℝ] (ℝ × Coord)) a :=
    hasStrictFDerivAt_tiltedTimeMap hρ ht q.property
  have hy : tiltedTimeMap ρ a = (t,y) :=
    Prod.ext rfl (tiltedGradient_apply_inverse hρ ht y)
  let G := hf.localInverse (tiltedTimeMap ρ) e a
  have hg : Tendsto G (𝓝 (t,y)) (𝓝 a) := by
    rw [← hy]
    exact hf.localInverse_tendsto
  have hi : ∀ᶠ x in 𝓝 (t,y), tiltedTimeMap ρ (G x) = x := by
    rw [← hy]
    exact hf.eventually_right_inverse
  have hd : ∀ᶠ x in 𝓝 (t,y), (G x).2 ∈ strictDomain pauliBasis :=
    (continuous_snd.continuousAt.tendsto.comp hg).eventually
      (strictPauliDomain_open.mem_nhds q.property)
  let l := 𝓝[{z : ℝ × Coord | 0 ≤ z.1}] (t,y)
  have htime : ∀ᶠ z in l, 0 ≤ z.1 := self_mem_nhdsWithin
  have he : G =ᶠ[l] (fun z => (z.1,inverseTiltedPath hρ z.2 z.1)) := by
    filter_upwards [hi.filter_mono nhdsWithin_le_nhds, hd.filter_mono nhdsWithin_le_nhds, htime]
      with z hr hm hz
    have hfst := congrArg Prod.fst hr
    change (G z).1 = z.1 at hfst
    have hs : tiltedGradient ρ z.1 (G z).2 = z.2 := by
      have h := congrArg Prod.snd hr
      change tiltedGradient ρ (G z).1 (G z).2 = z.2 at h
      rwa [hfst] at h
    refine Prod.ext hfst ?_
    rw [inverseTiltedPath, dite_eq_left hz, ← hs]
    exact (congrArg Subtype.val (tiltedGradientInverse_apply_gradient hρ hz ⟨(G z).2,hm⟩)).symm
  change Tendsto _ l (𝓝 (t,inverseTiltedPath hρ y t))
  rw [inverseTiltedPath, dite_eq_left ht]
  exact (hg.mono_left nhdsWithin_le_nhds).congr' he
end Vienna08
