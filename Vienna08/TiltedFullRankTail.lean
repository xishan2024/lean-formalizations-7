module

public import Vienna08.TiltedGap
public import Vienna08.TiltedCoercivity
public import Vienna08.TiltedEntropyDerivative
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology BigOperators ComplexOrder

namespace Vienna08
set_option maxHeartbeats 650000
set_option maxRecDepth 2500

/-- Uniform L¹ tail from a scalar Lyapunov gap and quadratic energy decay. -/
theorem speed_integrable_of_energy_gap {g d v : ℝ → ℝ} {C μ : ℝ}
    (_hC : 0 ≤ C) (hμ : 0 < μ) (hv : AEStronglyMeasurable v ((volume : Measure ℝ).restrict (Ioi 1)))
    (hg : ∀ t ≥ 1, HasDerivAt g (d t) t)
    (hgap : ∀ t ≥ 1, 0 ≤ g t ∧ g t ≤ C/t)
    (hen : ∀ t ≥ 1, 0 ≤ v t ∧ μ*t*(v t)^2 ≤ -d t) :
    IntegrableOn v (Ioi 1) ∧ (∫ t in Ioi (1 : ℝ), v t) ≤ C/μ + 1 := by
  let G := fun t => Real.sqrt t * g t + C / Real.sqrt t
  let D := fun t => Real.sqrt t * d t + (g t-C/t)/(2*Real.sqrt t)
  let W := fun t : ℝ => 1/(t*Real.sqrt t)
  have hD (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) : HasDerivAt G (D t) t := by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hs := Real.sqrt_pos.mpr ht0
    have hsq := Real.sq_sqrt ht0.le
    have hroot := Real.hasDerivAt_sqrt ht0.ne'
    have H := (hroot.mul (hg t ht)).add ((hasDerivAt_const t C).div hroot hs.ne')
    convert H using 1
    unfold D
    field_simp
    linear_combination -C * hsq
  have hDneg (t : ℝ) (ht : t ≥ 1) :
      μ*(t*Real.sqrt t)*(v t)^2 ≤ -D t := by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hs := Real.sqrt_nonneg t
    have he := mul_le_mul_of_nonneg_left (hen t ht).2 hs
    have hcorr := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hgap t ht).2)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs)
    unfold D
    linarith [show Real.sqrt t * (μ * t * v t ^ 2) = μ * (t * Real.sqrt t) * (v t)^2 by ring]
  have hlimInv : Tendsto (fun t : ℝ => C / Real.sqrt t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul C
  have hlimG : Tendsto G atTop (𝓝 0) := by
    have hsmall : Tendsto (fun t => Real.sqrt t * g t) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ hlimInv
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        exact mul_nonneg (Real.sqrt_nonneg t) (hgap t ht).1
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht0 : 0 < t := zero_lt_one.trans_le ht
        have hs := Real.sqrt_pos.mpr ht0
        calc
          Real.sqrt t*g t ≤ Real.sqrt t*(C/t) := mul_le_mul_of_nonneg_left (hgap t ht).2 hs.le
          _ = C/Real.sqrt t := by
            field_simp
            linear_combination C * Real.sq_sqrt ht0.le
    simpa only [G,add_zero] using hsmall.add hlimInv
  have hDn (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) : D t ≤ 0 := by
    have hh := hDneg t ht.le
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hpos : 0 ≤ μ * (t * Real.sqrt t) * v t ^ 2 := by positivity
    linarith
  have hDI : IntegrableOn D (Ioi (1 : ℝ)) := integrableOn_Ioi_deriv_of_nonpos' hD hDn hlimG
  have hDI' : ∫ t in Ioi (1 : ℝ), D t = 0 - G 1 :=
    integral_Ioi_of_hasDerivAt_of_nonpos' hD hDn hlimG
  have hW (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) : HasDerivAt (fun x => -(2 / Real.sqrt x)) (W t) t := by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hs := Real.sqrt_pos.mpr ht0
    have H := ((hasDerivAt_const t (2 : ℝ)).div (Real.hasDerivAt_sqrt ht0.ne') hs.ne').neg
    convert H using 1
    unfold W
    field_simp
    linear_combination Real.sq_sqrt ht0.le
  have hWn (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) : 0 ≤ W t := by
    unfold W
    have ht0 : 0 < t := zero_lt_one.trans ht
    positivity
  have hWlim : Tendsto (fun t : ℝ => -(2 / Real.sqrt t)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (2 : ℝ)).neg
  have hWI : IntegrableOn W (Ioi (1 : ℝ)) := integrableOn_Ioi_deriv_of_nonneg' hW hWn hWlim
  have hWI' : ∫ t in Ioi (1 : ℝ), W t = 2 := by
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hW hWn hWlim
  let M := fun t => ((-D t)/μ + W t)/2
  have hMI : IntegrableOn M (Ioi (1 : ℝ)) :=
    ((hDI.neg.div_const μ).add hWI).div_const 2
  have hdom (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) : v t ≤ M t := by
    have ht0 : 0 < t := zero_lt_one.trans ht
    let w := t*Real.sqrt t
    have hw : 0 < w := mul_pos ht0 (Real.sqrt_pos.mpr ht0)
    have hy : 2*v t ≤ w*(v t)^2+1/w := by
      have H : (2*v t)*w ≤ (w*(v t)^2+1/w)*w := by
        have hm : (1/w)*w = 1 := by field_simp
        nlinarith [sq_nonneg (w*v t-1)]
      exact le_of_mul_le_mul_right H hw
    have he : w*(v t)^2 ≤ (-D t)/μ := by
      apply (le_div_iff₀ hμ).2
      linarith [show w*v t^2*μ = μ*(t*Real.sqrt t)*v t^2 by unfold w; ring, hDneg t ht.le]
    change v t ≤ ((-D t)/μ + 1/w)/2
    linarith
  have hvI : IntegrableOn v (Ioi (1 : ℝ)) := hMI.mono'
    hv ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hen t ht.le).1]
      exact hdom t ht)
  refine ⟨hvI,?_⟩
  have hc := setIntegral_mono_on hvI hMI measurableSet_Ioi hdom
  have hM' : (∫ t in Ioi (1 : ℝ), M t) = (G 1/μ+2)/2 := by
    unfold M
    rw [integral_div, integral_add (show Integrable (fun t => -D t/μ) _ from hDI.neg.div_const μ)
      hWI, integral_div, integral_neg, hDI',hWI']
    ring
  have hG1 : G 1 ≤ 2*C := by
    simpa only [G,Real.sqrt_one,one_mul,div_one,two_mul] using
      add_le_add_left (hgap 1 le_rfl).2 C
  rw [hM'] at hc
  have hh := div_le_div_of_nonneg_right hG1 hμ.le
  rw [mul_div_assoc] at hh
  linarith


theorem integrableOn_inverseTiltedSpeed_tail {ρ : Operator} (hρ : ρ.PosSemidef) (hrank : 3 ≤ ρ.rank) :
    IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  obtain ⟨q,hq,L,hL,hm⟩ := exists_finite_ppt_entropy_minimum hρ
  obtain ⟨μ,hμ,Hμ⟩ := tiltedHessian_uniform_coercive hρ hrank
  let K := Ioi (1 : ℝ) ×ˢ initialTiltBall
  let m := (volume : Measure ℝ).restrict (Ioi 1)
  let n := (volume : Measure Coord).restrict initialTiltBall
  let V := fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖
  have hn : IsFiniteMeasure n := ⟨by
    simpa [n] using initialTiltBall_compact.measure_lt_top (μ := volume)⟩
  have hcont : ContinuousOn V K := by
    intro z hz
    have ht : 0 < z.1 := zero_lt_one.trans hz.1
    have H : ContinuousAt (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1) z := by
      apply continuousAt_pi.mpr
      intro i
      exact continuousAt_inverseTiltedVelocity_coord hρ ht z.2 i
    exact H.norm.continuousWithinAt
  have hVM : AEStronglyMeasurable V (m.prod n) := by
    dsimp only [m,n]
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod initialTiltBall_compact.measurableSet)
  have hV (y : Coord) (hy : y ∈ initialTiltBall) :
      Integrable (fun t => V (t,y)) m ∧ (∫ t, V (t,y) ∂m) ≤ 248/μ+1 := by
    let f := fun t => entropyObjective ρ (inverseTiltedPath hρ y t)
    let g := fun t => f t - L
    let d := fun t => deriv f t
    have hv : AEStronglyMeasurable (fun t => V (t,y)) m := by
      have hc : ContinuousOn (fun t => V (t,y)) (Ioi (1 : ℝ)) :=
        hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hy⟩)
      exact hc.aestronglyMeasurable measurableSet_Ioi
    refine speed_integrable_of_energy_gap (C := 248) (g := g) (d := d)
      (by norm_num) hμ hv ?_ ?_ ?_
    · intro t ht
      exact ((hasDerivAt_inverseTiltedEntropy hρ y (zero_lt_one.trans_le ht)).differentiableAt.hasDerivAt).sub_const L
    · intro t ht
      exact ⟨inverseTiltedPath_gap_nonneg hρ hL hm (zero_le_one.trans ht) y,
        inverseTiltedPath_gap_uniform hρ hq hL (zero_lt_one.trans_le ht) hy⟩
    · intro t ht
      refine ⟨norm_nonneg _,?_⟩
      have ht0 : 0 < t := zero_lt_one.trans_le ht
      have hq' := (inverseTiltedPath_min hρ y t ht0.le).1
      rw [show -d t = dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t)
            (deriv (inverseTiltedPath hρ y) t))
            (deriv (inverseTiltedPath hρ y) t) from
        neg_deriv_inverseTiltedEntropy_eq_energy hρ y ht0]
      exact Hμ t ht0.le _ hq' _
  change Integrable V (((volume : Measure ℝ).prod (volume : Measure Coord)).restrict K)
  dsimp only [K]
  rw [← Measure.prod_restrict]
  change Integrable V (m.prod n)
  refine (integrable_prod_iff' hVM).2 ⟨?_,?_⟩
  · exact (ae_restrict_mem initialTiltBall_compact.measurableSet).mono fun y hy => (hV y hy).1
  · have hMeas := hVM.norm.prod_swap.integral_prod_right'
    refine (integrable_const (248/μ+1)).mono' hMeas ?_
    filter_upwards [ae_restrict_mem initialTiltBall_compact.measurableSet (μ := (volume : Measure Coord))] with y hy
    have hEq : (∫ t, ‖V (t,y)‖ ∂m) = ∫ t, V (t,y) ∂m := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => Real.norm_of_nonneg (norm_nonneg _)
    rw [hEq,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hV y hy).2

theorem integrableOn_inverseTiltedVelocity_rank_three {ρ : Operator} (hρ : ρ.PosSemidef) (hrank : 3 ≤ ρ.rank)
    (i : Fin 15) :
    IntegrableOn (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 0 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  have he : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext x; simp
  rw [he,union_prod]
  apply IntegrableOn.union (integrableOn_inverseTiltedVelocity_originWindow hρ 1 i)
  have hf := integrableOn_inverseTiltedSpeed_tail hρ hrank
  have hcont : ContinuousOn
      (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 1 ×ˢ initialTiltBall) := by
    intro z hz
    exact (continuousAt_inverseTiltedVelocity_coord hρ (zero_lt_one.trans hz.1)
      z.2 i).continuousWithinAt
  exact hf.mono' (hcont.aestronglyMeasurable
      (measurableSet_Ioi.prod initialTiltBall_compact.measurableSet))
    (Eventually.of_forall fun z => norm_le_pi_norm _ i)

theorem integrableOn_inverseTiltedVelocity_fullrank {ρ : Operator} (hρ : ρ.PosDef)
    (i : Fin 15) :
    IntegrableOn (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ.posSemidef z.2) z.1 i)
      (Ioi (0 : ℝ) ×ˢ initialTiltBall) (volume.prod volume) := by
  apply integrableOn_inverseTiltedVelocity_rank_three hρ.posSemidef _ i
  rw [Matrix.rank_of_isUnit ρ hρ.isUnit]
  norm_num [Basis, Qubit]

end Vienna08
