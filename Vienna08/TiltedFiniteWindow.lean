module

public import Vienna08.TiltedIntegralSplice
public import Vienna08.TiltedAverageLimit
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology BigOperators ComplexOrder

namespace Vienna08

set_option maxHeartbeats 1500000
set_option maxRecDepth 2500

/-- Joint continuity of the actual trajectory in time and tilt at positive times. -/
theorem continuousAt_inverseTiltedPair {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 < t) (y : Coord) :
    ContinuousAt (fun z : ℝ × Coord => (z.1, inverseTiltedPath hρ z.2 z.1)) (t,y) := by
  let q := tiltedGradientInverse hρ ht.le y
  let a : ℝ × Coord := (t, q.val)
  let e := tiltedTimeEquiv hρ ht.le q.property
  let G : ℝ × Coord → ℝ × Coord := fun z => (z.1, inverseTiltedPath hρ z.2 z.1)
  have hf : HasStrictFDerivAt (tiltedTimeMap ρ) (e : (ℝ × Coord) →L[ℝ] (ℝ × Coord)) a :=
    hasStrictFDerivAt_tiltedTimeMap hρ ht.le q.property
  have hy : tiltedTimeMap ρ a = (t,y) :=
    Prod.ext rfl (tiltedGradient_apply_inverse hρ ht.le y)
  have hleft : ∀ᶠ z in 𝓝 a, G (tiltedTimeMap ρ z) = z := by
    have ht' : ∀ᶠ z : ℝ × Coord in 𝓝 a, 0 < z.1 :=
      (continuous_fst.continuousAt (x := a)).tendsto.eventually (eventually_gt_nhds ht)
    have hq' : ∀ᶠ z : ℝ × Coord in 𝓝 a, z.2 ∈ strictDomain pauliBasis :=
      (continuous_snd.continuousAt (x := a)).tendsto.eventually
        (strictPauliDomain_open.mem_nhds q.property)
    filter_upwards [ht', hq'] with z hz hdom
    refine Prod.ext (by rfl) ?_
    change inverseTiltedPath hρ (tiltedGradient ρ z.1 z.2) z.1 = z.2
    rw [inverseTiltedPath, dite_eq_left hz.le]
    exact congrArg Subtype.val (tiltedGradientInverse_apply_gradient hρ hz.le ⟨z.2,hdom⟩)
  have heq : G =ᶠ[𝓝 (tiltedTimeMap ρ a)] hf.localInverse (tiltedTimeMap ρ) e a :=
    hf.localInverse_unique hleft
  have hG := hf.to_localInverse.congr_of_eventuallyEq heq.symm
  rw [hy] at hG
  exact hG.continuousAt

theorem continuousAt_hessianTimeState (ρ : Operator) (t : ℝ) {q : Coord}
    (hq : q ∈ strictDomain pauliBasis) :
    ContinuousAt (fun p : ℝ × Coord => hessianMatrix ρ p.1 p.2) (t,q) := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  let v : Coord := Pi.single i 1
  let w : Coord := Pi.single j 1
  let f : ℝ → Coord → ℝ := fun u x => tiltedSecondDirectional ρ u x v w
  let z : ℝ × Coord := (t,q)
  have h₀ : ContinuousAt (fun p : ℝ × Coord => f 0 p.2) z := by
    have hc : ContinuousAt (f 0) z.2 :=
      continuousAt_tiltedSecondDirectional ρ 0 hq v w
    exact hc.comp (f := Prod.snd) (continuous_snd.continuousAt (x := z))
  have h₁ : ContinuousAt (fun p : ℝ × Coord => f 1 p.2) z := by
    have hc : ContinuousAt (f 1) z.2 :=
      continuousAt_tiltedSecondDirectional ρ 1 hq v w
    exact hc.comp (f := Prod.snd) (continuous_snd.continuousAt (x := z))
  have heq : (fun p : ℝ × Coord => hessianMatrix ρ p.1 p.2 i j) =
      fun p => f 0 p.2 - p.1 * (f 0 p.2 - f 1 p.2) := by
    funext p
    unfold hessianMatrix f tiltedSecondDirectional
    ring
  rw [heq]
  exact h₀.sub (continuous_fst.continuousAt.mul (h₀.sub h₁))

theorem continuousAt_entropyForce (ρ : Operator) {q : Coord}
    (hq : q ∈ strictDomain pauliBasis) : ContinuousAt (entropyForce ρ) q := by
  rw [show entropyForce ρ = fun x => tiltedGradient ρ 0 x - tiltedGradient ρ 1 x from
    funext (entropyForce_eq_gradient_sub ρ)]
  exact (hasStrictFDerivAt_tiltedGradient ρ 0 hq).continuousAt.sub
    (hasStrictFDerivAt_tiltedGradient ρ 1 hq).continuousAt

/-- The actual velocity is jointly continuous away from the origin of time. -/
theorem continuousAt_inverseTiltedVelocity_coord {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 < t) (y : Coord) (i : Fin 15) :
    ContinuousAt (fun x : ℝ × Coord => deriv (inverseTiltedPath hρ x.2) x.1 i) (t,y) := by
  let x : ℝ × Coord := (t,y)
  let P : ℝ × Coord → ℝ × Coord := fun z => (z.1, inverseTiltedPath hρ z.2 z.1)
  let H : (ℝ × Coord) → Matrix (Fin 15) (Fin 15) ℝ :=
    fun z => hessianMatrix ρ (P z).1 (P z).2
  let F : (ℝ × Coord) → Coord := fun z => entropyForce ρ (P z).2
  have hP : ContinuousAt P x := continuousAt_inverseTiltedPair hρ ht y
  have hq : (P x).2 ∈ strictDomain pauliBasis := by
    change inverseTiltedPath hρ y t ∈ strictDomain pauliBasis
    rw [inverseTiltedPath, dite_eq_left ht.le]
    exact (tiltedGradientInverse hρ ht.le y).property
  have hh : ContinuousAt (fun z : ℝ × Coord => hessianMatrix ρ z.1 z.2) (P x) :=
    continuousAt_hessianTimeState ρ t hq
  have hH : ContinuousAt H x := hh.comp (f := P) hP
  have hc : ContinuousAt (entropyForce ρ) (P x).2 := continuousAt_entropyForce ρ hq
  have hF : ContinuousAt F x := hc.comp (f := fun z => (P z).2) hP.snd
  have hdne : (H x).det ≠ 0 := by
    change (hessianMatrix ρ t (P x).2).det ≠ 0
    rw [hessianMatrix_eq_toMatrix ρ t hq, LinearMap.det_toMatrix']
    exact (tiltedHessianCLM_det_pos hρ ht.le hq).ne'
  have hdet : Continuous (fun A : Matrix (Fin 15) (Fin 15) ℝ => A.det) :=
    continuous_id.matrix_det
  have hadj : Continuous (fun A : Matrix (Fin 15) (Fin 15) ℝ => A.adjugate) :=
    continuous_id.matrix_adjugate
  have hD : ContinuousAt (fun z => (H z).det) x :=
    hdet.continuousAt.comp (f := H) hH
  have hA : ContinuousAt (fun z => (H z).adjugate) x :=
    hadj.continuousAt.comp (f := H) hH
  have hN : ContinuousAt (fun z => ((H z).adjugate *ᵥ F z) i) x := by
    simp only [Matrix.mulVec, dotProduct]
    apply tendsto_finsetSum
    intro j _
    exact ((continuous_apply j).continuousAt.comp
      ((continuous_apply i).continuousAt.comp hA)).mul
      ((continuous_apply j).continuousAt.comp hF)
  refine (hN.div hD hdne).congr ?_
  have he : ∀ᶠ z : ℝ × Coord in 𝓝 x, 0 < z.1 :=
    (continuous_fst.continuousAt (x := x)).tendsto.eventually (eventually_gt_nhds ht)
  filter_upwards [he] with z hz
  have hq' := (tiltedGradientInverse hρ hz.le z.2).property
  have heq : (P z).2 = (tiltedGradientInverse hρ hz.le z.2).val := by
    change inverseTiltedPath hρ z.2 z.1 = _
    rw [inverseTiltedPath, dite_eq_left hz.le]
  have hd' : 0 < (H z).det := by
    change 0 < (hessianMatrix ρ z.1 (P z).2).det
    rw [heq, hessianMatrix_eq_toMatrix ρ z.1 hq', LinearMap.det_toMatrix']
    exact tiltedHessianCLM_det_pos hρ hz.le hq'
  have h := congrFun (det_smul_deriv_inverseTiltedPath hρ z.2 hz) i
  have hmul : (H z).det * deriv (inverseTiltedPath hρ z.2) z.1 i =
      ((H z).adjugate *ᵥ F z) i := by
    simpa only [H, F, heq, Pi.smul_apply, smul_eq_mul] using h
  exact (div_eq_iff hd'.ne').2 (by rw [mul_comm]; exact hmul.symm)

theorem integrableOn_inverseTiltedVelocity_finiteWindow {ρ : Operator}
    (hρ : ρ.PosSemidef) {a b : ℝ} (ha : 0 < a) (i : Fin 15) :
    IntegrableOn (fun x : ℝ × Coord => deriv (inverseTiltedPath hρ x.2) x.1 i)
      (Icc a b ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod initialTiltBall_compact)
  intro x hx
  exact (continuousAt_inverseTiltedVelocity_coord hρ (ha.trans_le hx.1.1) x.2 i).continuousWithinAt

end Vienna08
