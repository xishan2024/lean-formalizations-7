module

public import Vienna08.TiltedFiniteWindow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Interval ComplexOrder

namespace Vienna08
set_option autoImplicit false

/-- On a finite interval strictly after zero, the actual inverse-gradient
trajectory's coordinate change is its integrated time velocity. -/
theorem integral_inverseTiltedVelocity_eq_sub {ρ : Operator} (hρ : ρ.PosSemidef)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (y : Coord) (i : Fin 15) :
    (∫ t in a..b, deriv (inverseTiltedPath hρ y) t i) =
      inverseTiltedPath hρ y b i - inverseTiltedPath hρ y a i := by
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun u => inverseTiltedPath hρ y u i)
        (deriv (inverseTiltedPath hρ y) t i) t := by
    rw [Set.uIcc_of_le hab] at ht
    have h := inverseTiltedPath_hasDerivAt hρ y (ha.trans_le ht.1)
    have h' := hasDerivAt_pi.mp h i
    have he := congrArg (fun v : Coord => v i) h.deriv
    simpa only [he] using h'
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (ContinuousOn.intervalIntegrable_of_Icc hab ?_)
  intro t ht
  have hpair : ContinuousAt (fun u : ℝ => (u,y)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact ((continuousAt_inverseTiltedVelocity_coord hρ (ha.trans_le ht.1) y i)
    |>.comp (f := fun u : ℝ => (u,y)) hpair).continuousWithinAt

/-- The exact finite-time version of the tilted-coordinate reconstruction:
averaging the trajectory change equals the truncated adjugate-weight integral. -/
theorem integral_tiltedCoordinateSlice_finiteWindow_eq_avgSub {ρ : Operator}
    (hρ : ρ.PosSemidef) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (i : Fin 15) :
    (∫ t in a..b, ∫ q in strictDomain pauliBasis, tiltedCoordinateSlice ρ t i q) =
      ∫ y in initialTiltBall, (inverseTiltedPath hρ y b i - inverseTiltedPath hρ y a i) := by
  have hwindow := integrableOn_inverseTiltedVelocity_finiteWindow (b := b) hρ ha i
  have hn : Integrable (Function.uncurry (fun (t : ℝ) (y : Coord) =>
      deriv (inverseTiltedPath hρ y) t i))
      (((volume : Measure ℝ).restrict (Set.uIoc a b)).prod
        ((volume : Measure Coord).restrict initialTiltBall)) := by
    rw [Measure.prod_restrict, Set.uIoc_of_le hab]
    exact hwindow.mono_set (Set.prod_mono (fun _ h => ⟨h.1.le,h.2⟩) Subset.rfl)
  calc
    _ = ∫ t in a..b, ∫ y in initialTiltBall, deriv (inverseTiltedPath hρ y) t i := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact (integral_tiltedCoordinateSlice hρ (ha.trans_le ht.1) i).symm
    _ = ∫ y in initialTiltBall, (∫ t in a..b, deriv (inverseTiltedPath hρ y) t i) :=
      intervalIntegral_integral_swap hn
    _ = _ := by
      simp only [integral_inverseTiltedVelocity_eq_sub hρ ha hab]

/-- Full-rank convergence of the ordered, signed truncated integral with a fixed
positive lower endpoint. This does not assert absolute integrability to infinity. -/
theorem integral_tiltedCoordinateSlice_truncated_tendsto {ρ : Operator} (hρ : ρ.PosDef)
    {a : ℝ} (ha : 0 < a) :
    ∃ q ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q ∧
      ∀ i : Fin 15, Tendsto
        (fun b : ℝ => ∫ t in a..b, ∫ x in strictDomain pauliBasis, tiltedCoordinateSlice ρ t i x)
        atTop (𝓝 (((volume : Measure Coord) initialTiltBall).toReal * q i -
          ∫ y in initialTiltBall, inverseTiltedPath hρ.posSemidef y a i)) := by
  obtain ⟨q,hq,hm,hT⟩ := inverseTiltedPath_coord_integral_tendsto hρ
  refine ⟨q,hq,hm,fun i => ?_⟩
  let A : ℝ → ℝ := fun t => ∫ y in initialTiltBall, inverseTiltedPath hρ.posSemidef y t i
  have hA (t : ℝ) :
      IntegrableOn (fun y => inverseTiltedPath hρ.posSemidef y t i) initialTiltBall
        (volume : Measure Coord) :=
    ContinuousOn.integrableOn_compact initialTiltBall_compact
      (inverseTiltedPath_coord_continuous hρ.posSemidef t i).continuousOn
  refine ((hT i).sub_const (A a)).congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hab
  change A b - A a =
    ∫ t in a..b, ∫ x in strictDomain pauliBasis, tiltedCoordinateSlice ρ t i x
  rw [integral_tiltedCoordinateSlice_finiteWindow_eq_avgSub hρ.posSemidef ha hab i]
  exact (integral_sub (hA b) (hA a)).symm

end Vienna08
