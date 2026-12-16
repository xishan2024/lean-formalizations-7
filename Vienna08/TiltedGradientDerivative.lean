module

public import Vienna08.EntropyHessianContinuity
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

open Asymptotics Filter Matrix Set
open scoped BigOperators ComplexOrder Topology

namespace Vienna08

noncomputable def coordinateElementary (i j : Fin 15) : Coord →L[ℝ] Coord :=
  (ContinuousLinearMap.proj j).smulRight (Pi.single i 1)

noncomputable def tiltedHessianCLM (ρ : Operator) (t : ℝ) (q : Coord) :
    Coord →L[ℝ] Coord :=
  ∑ i : Fin 15, ∑ j : Fin 15,
    tiltedSecondDirectional ρ t q (Pi.single i 1) (Pi.single j 1) • coordinateElementary i j

theorem continuousAt_tiltedHessianCLM (ρ : Operator) (t : ℝ)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    ContinuousAt (tiltedHessianCLM ρ t) q := by
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (continuousAt_tiltedSecondDirectional ρ t hq _ _).smul continuousAt_const

theorem coe_tiltedHessianCLM (ρ : Operator) (t : ℝ)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) (w : Coord) :
    tiltedHessianCLM ρ t q w = tiltedHessianLinear ρ t hq w := by
  classical
  let L := tiltedHessianLinear ρ t hq
  have hw : w = ∑ j : Fin 15, w j • (Pi.single j (1 : ℝ) : Coord) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ h
      rw [Pi.single_eq_of_ne h.symm, mul_zero]
    · simp
  funext k
  calc
    tiltedHessianCLM ρ t q w k =
      ∑ j : Fin 15, tiltedSecondDirectional ρ t q (Pi.single k 1) (Pi.single j 1) * w j := by
        simp only [tiltedHessianCLM, ContinuousLinearMap.sum_apply, Finset.sum_apply,
          ContinuousLinearMap.smul_apply, coordinateElementary, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi
          apply Finset.sum_eq_zero
          intro j _
          rw [Pi.single_eq_of_ne hi.symm]
          simp
        · simp
    _ = L w k := by
      rw [show L w = L (∑ j : Fin 15, w j • (Pi.single j (1 : ℝ) : Coord)) from congrArg L hw,
        map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      change tiltedSecondDirectional ρ t q (Pi.single k 1) (Pi.single j 1) * w j =
        w j * tiltedSecondDirectional ρ t q (Pi.single k 1) (Pi.single j 1)
      exact mul_comm _ _

theorem hasDerivAt_tiltedGradient_line (ρ : Operator) (t : ℝ)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) (w : Coord) :
    HasDerivAt (fun s : ℝ => tiltedGradient ρ t (q + s • w))
      (tiltedHessianCLM ρ t q w) 0 := by
  rw [hasDerivAt_pi, coe_tiltedHessianCLM ρ t hq]
  intro i
  exact hasDerivAt_tiltedDirectional_line ρ t hq (Pi.single i 1) w

set_option maxHeartbeats 400000 in
theorem hasStrictFDerivAt_of_continuous_lineDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s)
    {q : E} (hq : q ∈ s) {f : E → E} {D : E → E →L[ℝ] E}
    (hD : ContinuousAt D q)
    (hline : ∀ x ∈ s, ∀ w : E,
      HasDerivAt (fun r : ℝ => f (x + r • w)) (D x w) 0) :
    HasStrictFDerivAt f (D q) q := by
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hnorm : ContinuousAt (fun x => ‖D x - D q‖) q := (hD.sub continuousAt_const).norm
  have he : ∀ᶠ x in 𝓝 q, ‖D x - D q‖ < ε := by
    apply hnorm (Iio_mem_nhds _)
    simpa only [sub_self, norm_zero] using hε
  have hsin : ∀ᶠ x in 𝓝 q, x ∈ s := hs.mem_nhds hq
  have hnear : ∀ᶠ x in 𝓝 q, x ∈ s ∧ ‖D x - D q‖ < ε := hsin.and he
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  change ∀ᶠ p in 𝓝 (q,q), ‖f p.1 - f p.2 - D q (p.1 - p.2)‖ ≤ ε * ‖p.1 - p.2‖
  rw [nhds_prod_eq]
  have hbn : ∀ᶠ x in 𝓝 q, x ∈ Metric.ball q δ := Metric.ball_mem_nhds q hδ
  filter_upwards [hbn.prod_mk hbn] with p hp
  let w := p.1 - p.2
  let z : ℝ → E := fun u => p.2 + u • w
  let g : ℝ → E := fun u => f (z u) - u • D q w
  have hzin (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : z u ∈ Metric.ball q δ := by
    have hh := convex_ball q δ hp.2 hp.1 (sub_nonneg.mpr hu.2) hu.1
      (sub_add_cancel (1 : ℝ) u)
    have heq : (1 - u) • p.2 + u • p.1 = z u := by
      dsimp [z, w]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [heq] at hh
  have hg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g ((D (z u) - D q) w) (Icc (0 : ℝ) 1) u := by
    have hzero := hline (z u) (hball (z u) (hzin u hu)).1 w
    have hzero' : HasDerivAt (fun r : ℝ => f (z u + r • w)) (D (z u) w) (u - u) := by
      simpa only [sub_self] using hzero
    have hshift : HasDerivAt (fun r : ℝ => r - u) 1 u := (hasDerivAt_id u).sub_const u
    have hcomp := hzero'.scomp u (h := fun r : ℝ => r - u) hshift
    have hd : HasDerivAt (fun r : ℝ => f (z r)) (D (z u) w) u := by
      simp only [one_smul] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards with r
      change f (z r) = f (z u + (r - u) • w)
      congr 1
      dsimp [z]
      rw [sub_smul]
      abel
    have hlin : HasDerivAt (fun r : ℝ => r • D q w) (D q w) u := by
      let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (D q w)
      have hL := (L.hasFDerivAt (x := u)).hasDerivAt
      change HasDerivAt (fun r : ℝ => r • D q w) ((1 : ℝ) • D q w) u at hL
      simpa only [one_smul] using hL
    exact (hd.sub hlin).hasDerivWithinAt
  have hb (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖(D (z u) - D q) w‖ ≤ ε * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hball (z u) (hzin u hu)).2.le (norm_nonneg _))
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb (convex_Icc 0 1)
    (left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one))
    (right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one))
  have h₁ : z 1 = p.1 := by simp [z,w,add_sub_cancel_left]
  have h₀ : z 0 = p.2 := by simp [z]
  change ‖f p.1 - f p.2 - D q w‖ ≤ ε * ‖w‖
  have heq : f p.1 - f p.2 - D q w = g 1 - g 0 := by
    simp only [g, h₁, h₀, one_smul, zero_smul, sub_zero]
    abel
  rw [heq]
  simpa only [sub_zero, norm_one, mul_one] using hmv

theorem hasStrictFDerivAt_tiltedGradient (ρ : Operator) (t : ℝ)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    HasStrictFDerivAt (tiltedGradient ρ t) (tiltedHessianCLM ρ t q) q :=
  hasStrictFDerivAt_of_continuous_lineDeriv strictPauliDomain_open hq
    (continuousAt_tiltedHessianCLM ρ t hq)
    (fun x hx => hasDerivAt_tiltedGradient_line ρ t hx)

end Vienna08
