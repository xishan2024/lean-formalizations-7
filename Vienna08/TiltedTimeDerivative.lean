module

public import Vienna08.TiltedParameter
public import Vienna08.TiltedLimit

@[expose] public section

open Set Filter Matrix ContinuousLinearMap
open scoped Topology BigOperators ComplexOrder

namespace Vienna08

set_option maxRecDepth 2500

theorem tiltedHessianCLM_affine_time (ρ : Operator) (t : ℝ) (q : Coord) :
    tiltedHessianCLM ρ t q =
      tiltedHessianCLM ρ 0 q - t • (tiltedHessianCLM ρ 0 q - tiltedHessianCLM ρ 1 q) := by
  unfold tiltedHessianCLM
  simp only [← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let a := tiltedSecondDirectional ρ 0 q (Pi.single i 1) (Pi.single j 1)
  let b := tiltedSecondDirectional ρ 1 q (Pi.single i 1) (Pi.single j 1)
  let e := coordinateElementary i j
  change tiltedSecondDirectional ρ t q (Pi.single i 1) (Pi.single j 1) • e =
    a • e - t • (a • e - b • e)
  have h : tiltedSecondDirectional ρ t q (Pi.single i 1) (Pi.single j 1) = a - t * (a-b) := by
    unfold a b tiltedSecondDirectional
    ring
  rw [h]
  apply ContinuousLinearMap.ext
  intro v
  funext k
  change (a - t * (a - b)) * e v k = a * e v k - t * (a * e v k - b * e v k)
  ring

theorem entropyForce_eq_gradient_sub (ρ : Operator) (q : Coord) :
    entropyForce ρ q = tiltedGradient ρ 0 q - tiltedGradient ρ 1 q := by
  rw [tiltedGradient_eq_barrier_sub_force ρ 1 q, one_smul, sub_sub_cancel]

/-- The block map used to differentiate the inverse jointly in elapsed time and tilt. -/
noncomputable def tiltedTimeMap (ρ : Operator) (x : ℝ × Coord) : ℝ × Coord :=
  (x.1, tiltedGradient ρ x.1 x.2)

noncomputable def tiltedTimeEquiv {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    (ℝ × Coord) ≃L[ℝ] (ℝ × Coord) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (tiltedHessianEquiv hρ ht hq)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (-entropyForce ρ q))

theorem hasStrictFDerivAt_tiltedTimeMap {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    HasStrictFDerivAt (tiltedTimeMap ρ)
      (tiltedTimeEquiv hρ ht hq : (ℝ × Coord) →L[ℝ] (ℝ × Coord)) (t, q) := by
  let x : ℝ × Coord := (t, q)
  let S := ContinuousLinearMap.snd ℝ ℝ Coord
  let T := ContinuousLinearMap.fst ℝ ℝ Coord
  let H₀ := tiltedHessianCLM ρ 0 q
  let H₁ := tiltedHessianCLM ρ 1 q
  have hf (u : ℝ) :
      HasStrictFDerivAt (fun z : ℝ × Coord => tiltedGradient ρ u z.2)
        ((tiltedHessianCLM ρ u q).comp S) x :=
    (hasStrictFDerivAt_tiltedGradient ρ u hq).comp x hasStrictFDerivAt_snd
  have ha : HasStrictFDerivAt (fun z : ℝ × Coord => entropyForce ρ z.2)
      (H₀.comp S - H₁.comp S) x := by
    exact ((hf 0).sub (hf 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (entropyForce_eq_gradient_sub ρ z.2).symm)
  have hb := (hf 0).sub (T.hasStrictFDerivAt.smul ha)
  have hb' : HasStrictFDerivAt (fun z : ℝ × Coord => tiltedGradient ρ z.1 z.2)
      (H₀.comp S - (t • (H₀.comp S - H₁.comp S) + T.smulRight (entropyForce ρ q))) x := by
    exact hb.congr_of_eventuallyEq
      (Eventually.of_forall fun z => (tiltedGradient_eq_barrier_sub_force ρ z.1 z.2).symm)
  change HasStrictFDerivAt (fun z => (T z, tiltedGradient ρ z.1 z.2)) _ x
  refine (T.hasStrictFDerivAt.prodMk hb').congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  change (w.1, (H₀.comp S - (t • (H₀.comp S - H₁.comp S) +
    T.smulRight (entropyForce ρ q))) w) = tiltedTimeEquiv hρ ht hq w
  rw [tiltedTimeEquiv, ContinuousLinearEquiv.skewProd_apply]
  congr 1
  change (H₀.comp S - (t • (H₀.comp S - H₁.comp S) +
    T.smulRight (entropyForce ρ q))) w =
      (tiltedHessianEquiv hρ ht hq : Coord →L[ℝ] Coord) w.2 +
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (-entropyForce ρ q)) w.1
  rw [coe_tiltedHessianEquiv hρ ht hq, tiltedHessianCLM_affine_time ρ t q]
  change H₀ w.2 - (t • (H₀ w.2 - H₁ w.2) + w.1 • entropyForce ρ q) =
    H₀ w.2 - t • (H₀ w.2 - H₁ w.2) + w.1 • (-entropyForce ρ q)
  rw [smul_neg]
  abel

/-- Equation (22) on positive time for the actual inverse-gradient path, without
any integrability condition. -/
theorem inverseTiltedPath_hasDerivAt {ρ : Operator} (hρ : ρ.PosSemidef)
    (y : Coord) {t : ℝ} (ht : 0 < t) :
    let q := tiltedGradientInverse hρ ht.le y
    HasDerivAt (inverseTiltedPath hρ y)
      ((tiltedHessianEquiv hρ ht.le q.property).symm (entropyForce ρ q.val)) t := by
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
  have hline : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Coord)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have hpath := hG.hasFDerivAt.comp_hasDerivAt t hline
  have hcoord := (ContinuousLinearMap.snd ℝ ℝ Coord).hasFDerivAt.comp_hasDerivAt t hpath
  change HasDerivAt (inverseTiltedPath hρ y)
    ((tiltedHessianEquiv hρ ht.le q.property).symm (entropyForce ρ q.val)) t
  have he : (e.symm ((1 : ℝ), (0 : Coord))).2 =
      (tiltedHessianEquiv hρ ht.le q.property).symm (entropyForce ρ q.val) := by
    simp [e, tiltedTimeEquiv, ContinuousLinearEquiv.skewProd_symm_apply]
  exact he ▸ hcoord

/-- The Jacobian determinant times the time derivative is the manuscript's adjugate
motion at positive time. This is the pointwise bridge, not an exchange of integrals. -/
theorem det_smul_deriv_inverseTiltedPath {ρ : Operator} (hρ : ρ.PosSemidef)
    (y : Coord) {t : ℝ} (ht : 0 < t) :
    let q := (tiltedGradientInverse hρ ht.le y).val
    (hessianMatrix ρ t q).det • deriv (inverseTiltedPath hρ y) t =
      (hessianMatrix ρ t q).adjugate *ᵥ entropyForce ρ q := by
  let q := tiltedGradientInverse hρ ht.le y
  let e := tiltedHessianEquiv hρ ht.le q.property
  let v := e.symm (entropyForce ρ q.val)
  let H := hessianMatrix ρ t q.val
  change H.det • deriv (inverseTiltedPath hρ y) t = H.adjugate *ᵥ entropyForce ρ q.val
  have hd : deriv (inverseTiltedPath hρ y) t = v :=
    (inverseTiltedPath_hasDerivAt hρ y ht).deriv
  have hv : H *ᵥ v = entropyForce ρ q.val := by
    calc
      H *ᵥ v = tiltedHessianCLM ρ t q.val v := by
        rw [show H = LinearMap.toMatrix' (tiltedHessianCLM ρ t q.val).toLinearMap from
          hessianMatrix_eq_toMatrix ρ t q.property, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
        rfl
      _ = e v := (congrArg (fun L : Coord →L[ℝ] Coord => L v)
        (coe_tiltedHessianEquiv hρ ht.le q.property)).symm
      _ = entropyForce ρ q.val := e.apply_symm_apply _
  rw [hd, ← hv, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

end Vienna08
