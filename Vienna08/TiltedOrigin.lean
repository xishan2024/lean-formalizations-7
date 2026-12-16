module

public import Vienna08.TiltedFiniteReconstruction
public import Vienna08.InitialAverage

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped Topology ComplexOrder

namespace Vienna08

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- At time zero the actual path is the restriction of the local
implicit inverse to nonnegative time. -/
theorem inverseTiltedPath_tendsto_zero_right {ρ : Operator} (hρ : ρ.PosSemidef)
    (y : Coord) :
    Tendsto (inverseTiltedPath hρ y) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (inverseTiltedPath hρ y 0)) := by
  let q := tiltedGradientInverse hρ (le_refl (0 : ℝ)) y
  let a : ℝ × Coord := (0,q.val)
  let e := tiltedTimeEquiv hρ (le_refl (0 : ℝ)) q.property
  have hf : HasStrictFDerivAt (tiltedTimeMap ρ) (e : (ℝ × Coord) →L[ℝ] (ℝ × Coord)) a :=
    hasStrictFDerivAt_tiltedTimeMap hρ (le_refl (0 : ℝ)) q.property
  have hy : tiltedTimeMap ρ a = (0,y) :=
    Prod.ext rfl (tiltedGradient_apply_inverse hρ (le_refl (0 : ℝ)) y)
  let G := hf.localInverse (tiltedTimeMap ρ) e a
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] 0
  let p : ℝ → ℝ × Coord := fun t => (t,y)
  have hp : Tendsto p l (𝓝 (0,y)) :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hg : Tendsto G (𝓝 (0,y)) (𝓝 a) := by
    rw [← hy]
    exact hf.localInverse_tendsto
  have hi : ∀ᶠ x in 𝓝 (0,y), tiltedTimeMap ρ (G x) = x := by
    rw [← hy]
    exact hf.eventually_right_inverse
  have hd : ∀ᶠ x in 𝓝 (0,y), (G x).2 ∈ strictDomain pauliBasis :=
    (continuous_snd.continuousAt.tendsto.comp hg).eventually
      (strictPauliDomain_open.mem_nhds q.property)
  have htime : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  have he : (fun t => (G (p t)).2) =ᶠ[l] inverseTiltedPath hρ y := by
    filter_upwards [hp.eventually hi, hp.eventually hd, htime] with t hr hm ht
    have hfst : (G (p t)).1 = t := congrArg Prod.fst hr
    have hs : tiltedGradient ρ t (G (p t)).2 = y := by
      have h := congrArg Prod.snd hr
      change tiltedGradient ρ (G (p t)).1 (G (p t)).2 = y at h
      rwa [hfst] at h
    rw [inverseTiltedPath, dite_eq_left ht.le]
    calc
      (G (p t)).2 = (tiltedGradientInverse hρ ht.le
          (tiltedGradient ρ t (G (p t)).2)).val :=
        (congrArg Subtype.val (tiltedGradientInverse_apply_gradient hρ ht.le
          ⟨(G (p t)).2,hm⟩)).symm
      _ = (tiltedGradientInverse hρ ht.le y).val := by rw [hs]
  have h := (continuous_snd.continuousAt.tendsto.comp (hg.comp hp)).congr' he
  rw [inverseTiltedPath, dite_eq_left (le_refl (0 : ℝ))]
  exact h

/-- Removing a positive lower cutoff does not leave an initial tilt-average
term, even for singular inputs. -/
theorem inverseTiltedPath_coord_integral_tendsto_zero_right {ρ : Operator}
    (hρ : ρ.PosSemidef) (i : Fin 15) :
    Tendsto (fun t : ℝ => ∫ y in initialTiltBall, inverseTiltedPath hρ y t i)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  let μ : Measure Coord := volume.restrict initialTiltBall
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] 0
  have : IsFiniteMeasure μ := ⟨by
    simpa [μ] using initialTiltBall_compact.measure_lt_top (μ := volume)⟩
  have htime : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := l)
    (F := fun (t : ℝ) (y : Coord) => inverseTiltedPath hρ y t i)
    (f := fun y => inverseTiltedPath hρ y 0 i) (fun _ => (8 : ℝ))
    (Eventually.of_forall fun t => (inverseTiltedPath_coord_continuous hρ t i).aestronglyMeasurable)
    (htime.mono fun t ht => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact strictDomain_coordinate_bound (inverseTiltedPath_min hρ y t ht.le).1 i)
    (integrable_const 8)
    (Eventually.of_forall fun y =>
      (continuous_apply i).continuousAt.tendsto.comp (inverseTiltedPath_tendsto_zero_right hρ y))
  have hz : (∫ y, inverseTiltedPath hρ y 0 i ∂μ) = 0 := by
    simpa only [μ, inverseTiltedPath, dite_eq_left (le_refl (0 : ℝ))] using
      initialMinimizer_coord_integral_zero hρ i
  rwa [hz] at h

/-- For full-rank inputs the ordered signed window limit recovers the
optimizer after the lower endpoint is removed. The two limits are explicitly
iterated; no absolute product integrability is asserted. -/
theorem integral_tiltedCoordinateSlice_iterated_limits {ρ : Operator} (hρ : ρ.PosDef) :
    ∃ q ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q ∧
      ∃ G : Fin 15 → ℝ → ℝ,
        (∀ i a, 0 < a → Tendsto
          (fun b : ℝ => ∫ t in a..b, ∫ x in strictDomain pauliBasis, tiltedCoordinateSlice ρ t i x)
          atTop (𝓝 (G i a))) ∧
        (∀ i, Tendsto (G i) (𝓝[Set.Ioi (0 : ℝ)] 0)
          (𝓝 (((volume : Measure Coord) initialTiltBall).toReal * q i))) := by
  obtain ⟨q,hq,hm,H⟩ := inverseTiltedPath_coord_integral_tendsto hρ
  let A : ℝ → Fin 15 → ℝ := fun t i => ∫ y in initialTiltBall, inverseTiltedPath hρ.posSemidef y t i
  refine ⟨q,hq,hm,fun i a =>
    ((volume : Measure Coord) initialTiltBall).toReal * q i - A a i, ?_, ?_⟩
  · intro i a ha
    have hA (t : ℝ) :
        IntegrableOn (fun y => inverseTiltedPath hρ.posSemidef y t i) initialTiltBall
          (volume : Measure Coord) :=
      ContinuousOn.integrableOn_compact initialTiltBall_compact
        (inverseTiltedPath_coord_continuous hρ.posSemidef t i).continuousOn
    refine ((H i).sub_const (A a i)).congr' ?_
    filter_upwards [eventually_ge_atTop a] with b hab
    change A b i - A a i =
      ∫ t in a..b, ∫ x in strictDomain pauliBasis, tiltedCoordinateSlice ρ t i x
    rw [integral_tiltedCoordinateSlice_finiteWindow_eq_avgSub hρ.posSemidef ha hab i]
    exact (integral_sub (hA b) (hA a)).symm
  · intro i
    simpa only [sub_zero] using (tendsto_const_nhds.sub
      (inverseTiltedPath_coord_integral_tendsto_zero_right hρ.posSemidef i))

end Vienna08
