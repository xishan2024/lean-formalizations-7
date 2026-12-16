module

public import Vienna08.TiltedGap

@[expose] public section

open Set Filter Matrix Asymptotics
open scoped Topology BigOperators ComplexOrder

namespace Vienna08
set_option maxHeartbeats 650000
set_option maxRecDepth 2500

noncomputable def dotCoordCLM (a : Coord) : Coord →L[ℝ] ℝ :=
  ∑ j, a j • ContinuousLinearMap.proj j

theorem dotCoordCLM_apply (a b : Coord) : dotCoordCLM a b = dot a b := by
  simp [dotCoordCLM, dot, smul_eq_mul]

theorem dot_sub_left_coord (a b c : Coord) : dot (a-b) c = dot a c - dot b c := by
  unfold dot
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem abs_dot_le_norm_coord (a b : Coord) : |dot a b| ≤ 15 * ‖a‖ * ‖b‖ := by
  unfold dot
  calc
    |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 15, ‖a‖*‖b‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i) (norm_nonneg _) (norm_nonneg _)
    _ = 15 * ‖a‖ * ‖b‖ := by simp; ring

theorem entropyForce_pairing {q : Coord} (hq : q ∈ strictDomain pauliBasis)
    (ρ : Operator) (v : Coord) :
    dot (entropyForce ρ q) v =
      (ρ * dLog (affineState pauliBasis q) (chartDirection pauliBasis v)).trace.re := by
  rw [entropyForce_eq_gradient_sub, dot_sub_left_coord, ← tiltedDirectional_eq_dot_gradient ρ 0 hq,
    ← tiltedDirectional_eq_dot_gradient ρ 1 hq]
  simp only [tiltedDirectional, zero_mul, sub_zero, one_mul]
  ring

theorem entropyObjective_support_force {ρ : Operator} (hρ : ρ.PosSemidef)
    {q r : Coord} (hq : q ∈ strictDomain pauliBasis) (hr : r ∈ strictDomain pauliBasis) :
    -dot (entropyForce ρ q) (r-q) ≤ entropyObjective ρ r - entropyObjective ρ q := by
  rw [entropyForce_pairing hq]
  have h := affineState_add_direction pauliBasis q (r-q) 1
  rw [one_smul ℝ, show q+(r-q)=r by abel] at h
  simp only [one_smul] at h
  have hc : chartDirection pauliBasis (r-q) = affineState pauliBasis r - affineState pauliBasis q := by
    rw [h,add_sub_cancel_left]
  rw [hc]
  exact entropyObjective_support_positive hρ hq hr

theorem hasFDerivAt_entropyObjective_force {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    HasFDerivAt (entropyObjective ρ) (-(dotCoordCLM (entropyForce ρ q))) q := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  let F := entropyForce ρ
  let f := entropyObjective ρ
  have hc : ContinuousAt (fun x => F q - F x) q :=
    continuousAt_const.sub (continuousAt_entropyForce ρ hq)
  have hclose : ∀ᶠ x in 𝓝 q, ‖F q - F x‖ < ε/15 := by
    have ht : Tendsto (fun x => ‖F q - F x‖) (𝓝 q) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using hc.norm.tendsto
    exact ht.eventually (eventually_lt_nhds (by positivity))
  filter_upwards [strictPauliDomain_open.mem_nhds hq,hclose] with x hx hxc
  have h1 := entropyObjective_support_force hρ hq hx
  have h2 := entropyObjective_support_force hρ hx hq
  have hflip : dot (F x) (q-x) = -(dot (F x) (x-q)) := by
    unfold dot
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  change -dot (F q) (x-q) ≤ f x-f q at h1
  change -dot (F x) (q-x) ≤ f q-f x at h2
  rw [hflip] at h2
  have hn : 0 ≤ f x - f q + dot (F q) (x-q) := by linarith
  have hle : f x - f q + dot (F q) (x-q) ≤ dot (F q - F x) (x-q) := by
    rw [dot_sub_left_coord]
    linarith
  have hb := abs_dot_le_norm_coord (F q-F x) (x-q)
  have hsmall : 15 * ‖F q-F x‖ * ‖x-q‖ ≤ ε * ‖x-q‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [Real.norm_eq_abs, show (-dotCoordCLM (entropyForce ρ q)) (x-q) =
    -(dotCoordCLM (entropyForce ρ q) (x-q)) by rfl, sub_neg_eq_add]
  rw [dotCoordCLM_apply]
  exact (abs_of_nonneg hn).le.trans (hle.trans ((le_abs_self _).trans (hb.trans hsmall)))


theorem hasDerivAt_inverseTiltedEntropy {ρ : Operator} (hρ : ρ.PosSemidef)
    (y : Coord) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => entropyObjective ρ (inverseTiltedPath hρ y s))
      (-dot (entropyForce ρ (inverseTiltedPath hρ y t))
        (deriv (inverseTiltedPath hρ y) t)) t := by
  have hs := (inverseTiltedPath_min hρ y t ht.le).1
  have hp := (inverseTiltedPath_hasDerivAt hρ y ht).differentiableAt.hasDerivAt
  have H := (hasFDerivAt_entropyObjective_force hρ hs).comp_hasDerivAt t hp
  change HasDerivAt (fun s => entropyObjective ρ (inverseTiltedPath hρ y s))
    (-(dotCoordCLM (entropyForce ρ (inverseTiltedPath hρ y t))
      (deriv (inverseTiltedPath hρ y) t))) t at H
  rwa [dotCoordCLM_apply] at H

theorem neg_deriv_inverseTiltedEntropy_eq_energy {ρ : Operator} (hρ : ρ.PosSemidef)
    (y : Coord) {t : ℝ} (ht : 0 < t) :
    let q := inverseTiltedPath hρ y t
    let v := deriv (inverseTiltedPath hρ y) t;
    -deriv (fun s => entropyObjective ρ (inverseTiltedPath hρ y s)) t =
      dot (tiltedHessianCLM ρ t q v) v := by
  let z := tiltedGradientInverse hρ ht.le y
  have hz : inverseTiltedPath hρ y t = z.val := by
    rw [inverseTiltedPath,dite_eq_left ht.le]
  let e := tiltedHessianEquiv hρ ht.le z.property
  have hv : deriv (inverseTiltedPath hρ y) t = e.symm (entropyForce ρ z.val) :=
    (inverseTiltedPath_hasDerivAt hρ y ht).deriv
  have he : tiltedHessianCLM ρ t z.val (e.symm (entropyForce ρ z.val)) = entropyForce ρ z.val := by
    rw [← coe_tiltedHessianEquiv hρ ht.le z.property]
    exact e.apply_symm_apply _
  dsimp only
  rw [(hasDerivAt_inverseTiltedEntropy hρ y ht).deriv, neg_neg, hz,hv,he]

end Vienna08
