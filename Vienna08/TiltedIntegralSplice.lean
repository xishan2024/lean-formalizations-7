module

public import Vienna08.TiltedTimeDerivative
public import Vienna08.TiltedFiber
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder

namespace Vienna08

noncomputable def tiltedAdjugateMotion (ρ : Operator) (t : ℝ) (q : Coord) (i : Fin 15) : ℝ :=
  (((hessianMatrix ρ t q).adjugate) *ᵥ entropyForce ρ q) i

def admissibleTime (ρ : Operator) (q : Coord) : Set ℝ :=
  (fun t : ℝ => tiltedGradient ρ t q) ⁻¹' initialTiltBall

noncomputable def tiltedCoordinateSlice (ρ : Operator) (t : ℝ) (i : Fin 15)
    (q : Coord) : ℝ :=
  (admissibleTime ρ q).indicator (fun s => tiltedAdjugateMotion ρ s q i) t

theorem admissibleTime_measurable (ρ : Operator) (q : Coord) :
    MeasurableSet (admissibleTime ρ q) := by
  have hc : Continuous (fun t : ℝ => tiltedGradient ρ t q) := by
    have he : (fun t : ℝ => tiltedGradient ρ t q) = fun t =>
        tiltedGradient ρ 0 q - t • entropyForce ρ q := by
      funext t
      exact tiltedGradient_eq_barrier_sub_force ρ t q
    rw [he]
    exact continuous_const.sub (continuous_id.smul continuous_const)
  exact hc.measurable initialTiltBall_measurable

theorem tiltedCoordinateSlice_jacobian {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 < t) (i : Fin 15) {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    |(tiltedHessianCLM ρ t q).det| •
      (initialTiltBall.indicator (fun y => deriv (inverseTiltedPath hρ y) t i)) (tiltedGradient ρ t q) =
      tiltedCoordinateSlice ρ t i q := by
  simp only [abs_of_pos (tiltedHessianCLM_det_pos hρ ht.le hq),
    tiltedCoordinateSlice, admissibleTime]
  by_cases hy : tiltedGradient ρ t q ∈ initialTiltBall
  · rw [indicator_of_mem hy, indicator_of_mem (show t ∈
      (fun s : ℝ => tiltedGradient ρ s q) ⁻¹' initialTiltBall from hy)]
    have hdet : (hessianMatrix ρ t q).det = (tiltedHessianCLM ρ t q).det := by
      rw [hessianMatrix_eq_toMatrix ρ t hq, LinearMap.det_toMatrix']
    rw [← hdet]
    have hd := det_smul_deriv_inverseTiltedPath hρ (tiltedGradient ρ t q) ht
    rw [tiltedGradientInverse_apply_gradient hρ ht.le ⟨q,hq⟩] at hd
    exact congrFun hd i
  · rw [indicator_of_notMem hy, indicator_of_notMem (show t ∉
      (fun s : ℝ => tiltedGradient ρ s q) ⁻¹' initialTiltBall from hy), smul_zero]

theorem integral_tiltedCoordinateSlice {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 < t) (i : Fin 15) :
    (∫ y in initialTiltBall, deriv (inverseTiltedPath hρ y) t i) =
      ∫ q in strictDomain pauliBasis, tiltedCoordinateSlice ρ t i q := by
  let g : Coord → ℝ := initialTiltBall.indicator (fun y => deriv (inverseTiltedPath hρ y) t i)
  have hm := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure Coord)) (f := tiltedGradient ρ t) (f' := tiltedHessianCLM ρ t)
    strictPauliDomain_open.measurableSet
    (fun q hq => (hasStrictFDerivAt_tiltedGradient ρ t hq).hasFDerivAt.hasFDerivWithinAt)
    (tiltedGradient_injOn hρ ht.le) g
  rw [tiltedGradient_image_eq_univ hρ ht.le, Measure.restrict_univ] at hm
  have hg : (∫ y : Coord, g y) = ∫ y in initialTiltBall, deriv (inverseTiltedPath hρ y) t i :=
    integral_indicator initialTiltBall_measurable
  rw [← hg, hm]
  apply setIntegral_congr_fun strictPauliDomain_open.measurableSet
  intro q hq
  exact tiltedCoordinateSlice_jacobian hρ ht i hq

theorem integrableOn_tiltedCoordinateSlice_iff {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 < t) (i : Fin 15) :
    IntegrableOn (fun q => tiltedCoordinateSlice ρ t i q) (strictDomain pauliBasis) ↔
      IntegrableOn (fun y => deriv (inverseTiltedPath hρ y) t i) initialTiltBall := by
  let g : Coord → ℝ := initialTiltBall.indicator (fun y => deriv (inverseTiltedPath hρ y) t i)
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (μ := (volume : Measure Coord)) (f := tiltedGradient ρ t) (f' := tiltedHessianCLM ρ t)
    strictPauliDomain_open.measurableSet
    (fun q hq => (hasStrictFDerivAt_tiltedGradient ρ t hq).hasFDerivAt.hasFDerivWithinAt)
    (tiltedGradient_injOn hρ ht.le) g
  rw [tiltedGradient_image_eq_univ hρ ht.le, integrableOn_univ] at h
  have hm : Integrable g ↔
      IntegrableOn (fun y => deriv (inverseTiltedPath hρ y) t i) initialTiltBall :=
    integrable_indicator_iff initialTiltBall_measurable
  have he (q : Coord) (hq : q ∈ strictDomain pauliBasis) :=
    tiltedCoordinateSlice_jacobian hρ ht i hq
  refine ⟨fun h₁ => hm.mp (h.mpr (h₁.congr_fun (fun q hq => (he q hq).symm)
      strictPauliDomain_open.measurableSet)), fun h₂ => ?_⟩
  exact (h.mp (hm.mpr h₂)).congr_fun he strictPauliDomain_open.measurableSet

theorem integral_tiltedSlice_time (ρ : Operator) (q : Coord) (i : Fin 15) :
    (∫ t in Ioi (0 : ℝ), tiltedCoordinateSlice ρ t i q) = manuscriptWeight ρ q i := by
  change (∫ t in Ioi (0 : ℝ), (admissibleTime ρ q).indicator
    (fun s => tiltedAdjugateMotion ρ s q i) t) = _
  rw [restrict_Ioi_eq_restrict_Ici, setIntegral_indicator (admissibleTime_measurable ρ q)]
  exact integral_tiltedAdjugateMotion ρ q i

/-- The change of order for the manuscript weight. Absolute integrability is an
explicit proof obligation here, not an assertion made by this lemma. -/
theorem integral_time_tiltedCoordinate_eq_weight {ρ : Operator} (hρ : ρ.PosSemidef)
    (i : Fin 15)
    (habs : Integrable (fun p : ℝ × Coord => tiltedCoordinateSlice ρ p.1 i p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (strictDomain pauliBasis)))) :
    (∫ t in Ioi (0 : ℝ), ∫ y in initialTiltBall, deriv (inverseTiltedPath hρ y) t i) =
      ∫ q in strictDomain pauliBasis, manuscriptWeight ρ q i := by
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∫ q in strictDomain pauliBasis, tiltedCoordinateSlice ρ t i q := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact integral_tiltedCoordinateSlice hρ ht i
    _ = ∫ q in strictDomain pauliBasis, ∫ t in Ioi (0 : ℝ), tiltedCoordinateSlice ρ t i q :=
      integral_integral_swap habs
    _ = _ := by simp only [integral_tiltedSlice_time]

end Vienna08
