module

public import Vienna08.TiltedOriginContinuity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology BigOperators ComplexOrder

namespace Vienna08

set_option maxHeartbeats 1500000
set_option maxRecDepth 2500



abbrev TiltedHessMatrix := Matrix (Fin 15) (Fin 15) ℝ

noncomputable def adjugateNumerator (i : Fin 15) (z : TiltedHessMatrix × Coord) : ℝ :=
  (z.1.adjugate *ᵥ z.2) i

private theorem continuous_adjugateNumerator (i : Fin 15) :
    Continuous (adjugateNumerator i) := by
  unfold adjugateNumerator
  have h₁ : Continuous (fun z : TiltedHessMatrix × Coord => z.1.adjugate) :=
    continuous_fst.matrix_adjugate
  have h₂ : Continuous (fun z : TiltedHessMatrix × Coord => z.1.adjugate *ᵥ z.2) :=
    h₁.matrix_mulVec continuous_snd
  exact (continuous_apply i).comp h₂

noncomputable def adjugateVelocity (i : Fin 15) (z : TiltedHessMatrix × Coord) : ℝ :=
  adjugateNumerator i z / z.1.det

private theorem continuousAt_adjugateVelocity (i : Fin 15) (z : TiltedHessMatrix × Coord)
    (hz : z.1.det ≠ 0) : ContinuousAt (adjugateVelocity i) z := by
  unfold adjugateVelocity
  exact (continuous_adjugateNumerator i).continuousAt.div
    (continuous_fst.matrix_det.continuousAt) hz


noncomputable def tiltedStateVelocity (ρ : Operator) (i : Fin 15) (z : ℝ × Coord) : ℝ :=
  adjugateVelocity i (hessianMatrix ρ z.1 z.2,entropyForce ρ z.2)

theorem continuousAt_tiltedStateVelocity {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {q : Coord} (hq : q ∈ strictDomain pauliBasis)
    (i : Fin 15) : ContinuousAt (tiltedStateVelocity ρ i) (t,q) := by
  let T : (ℝ × Coord) → TiltedHessMatrix × Coord :=
    fun z => (hessianMatrix ρ z.1 z.2,entropyForce ρ z.2)
  have hH : ContinuousAt (fun z : ℝ × Coord => hessianMatrix ρ z.1 z.2) (t,q) :=
    continuousAt_hessianTimeState ρ t hq
  have hF : ContinuousAt (fun z : ℝ × Coord => entropyForce ρ z.2) (t,q) := by
    have hS : ContinuousAt (Prod.snd : ℝ × Coord → Coord) (t,q) :=
      continuous_snd.continuousAt
    have hE : ContinuousAt (entropyForce ρ) (Prod.snd (t,q)) :=
      continuousAt_entropyForce ρ hq
    exact hE.comp (f := Prod.snd) hS
  have hd : (T (t,q)).1.det ≠ 0 := by
    change (hessianMatrix ρ t q).det ≠ 0
    rw [hessianMatrix_eq_toMatrix ρ t hq, LinearMap.det_toMatrix']
    exact (tiltedHessianCLM_det_pos hρ ht hq).ne'
  have hT : ContinuousAt T (t,q) := hH.prodMk hF
  exact (continuousAt_adjugateVelocity i (T (t,q)) hd).comp (f := T) hT

noncomputable def inverseTiltedVelocityExtension {ρ : Operator} (hρ : ρ.PosSemidef)
    (i : Fin 15) (z : ℝ × Coord) : ℝ :=
  tiltedStateVelocity ρ i (z.1,inverseTiltedPath hρ z.2 z.1)

/-- Continuous right extension of velocity via the adjugate formula. -/
theorem continuousWithinAt_inverseTiltedVelocity_extension {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (y : Coord) (i : Fin 15) :
    ContinuousWithinAt (inverseTiltedVelocityExtension hρ i) {z | 0 ≤ z.1} (t,y) := by
  let P : ℝ × Coord → ℝ × Coord := fun z => (z.1,inverseTiltedPath hρ z.2 z.1)
  have hP : ContinuousWithinAt P {z | 0 ≤ z.1} (t,y) :=
    continuousWithinAt_inverseTiltedPair_nonneg hρ ht y
  have hq : inverseTiltedPath hρ y t ∈ strictDomain pauliBasis := by
    rw [inverseTiltedPath, dite_eq_left ht]
    exact (tiltedGradientInverse hρ ht y).property
  exact (continuousAt_tiltedStateVelocity hρ ht hq i).comp_continuousWithinAt (f := P) hP

/-- The actual positive-time velocity is absolutely integrable up to the
origin on every bounded nonnegative time window, including singular inputs. -/
theorem integrableOn_inverseTiltedVelocity_originWindow {ρ : Operator}
    (hρ : ρ.PosSemidef) (b : ℝ) (i : Fin 15) :
    IntegrableOn (fun x : ℝ × Coord => deriv (inverseTiltedPath hρ x.2) x.1 i)
      (Ioc 0 b ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  let V := inverseTiltedVelocityExtension hρ i
  have hV : ContinuousOn V (Icc 0 b ×ˢ initialTiltBall) := by
    intro z hz
    exact (continuousWithinAt_inverseTiltedVelocity_extension hρ hz.1.1 z.2 i).mono
      (fun _ hw => hw.1.1)
  have hI : IntegrableOn V (Ioc 0 b ×ˢ initialTiltBall)
      ((volume : Measure ℝ).prod (volume : Measure Coord)) :=
    (hV.integrableOn_compact (isCompact_Icc.prod initialTiltBall_compact)).mono_set
      (fun z hz => ⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩)
  refine hI.congr_fun (fun z hz => ?_) (measurableSet_Ioc.prod initialTiltBall_compact.measurableSet)
  have ht : 0 < z.1 := hz.1.1
  let q := (tiltedGradientInverse hρ ht.le z.2).val
  let A := hessianMatrix ρ z.1 q
  have hq : inverseTiltedPath hρ z.2 z.1 = q := by
    rw [inverseTiltedPath, dite_eq_left ht.le]
  have hm := (tiltedGradientInverse hρ ht.le z.2).property
  have hd : A.det ≠ 0 := by
    change (hessianMatrix ρ z.1 q).det ≠ 0
    rw [hessianMatrix_eq_toMatrix ρ z.1 hm, LinearMap.det_toMatrix']
    exact (tiltedHessianCLM_det_pos hρ ht.le hm).ne'
  have h := congrFun (det_smul_deriv_inverseTiltedPath hρ z.2 ht) i
  have hmul : A.det * deriv (inverseTiltedPath hρ z.2) z.1 i =
      (A.adjugate *ᵥ entropyForce ρ q) i := by
    simpa only [A, hq, Pi.smul_apply, smul_eq_mul] using h
  change inverseTiltedVelocityExtension hρ i z = _
  unfold inverseTiltedVelocityExtension tiltedStateVelocity adjugateVelocity adjugateNumerator
  change (let q' := inverseTiltedPath hρ z.2 z.1
    let A' := hessianMatrix ρ z.1 q'
    (A'.adjugate *ᵥ entropyForce ρ q') i / A'.det) = _
  rw [hq]
  exact (div_eq_iff hd).2 (by rw [mul_comm]; exact hmul.symm)

end Vienna08
