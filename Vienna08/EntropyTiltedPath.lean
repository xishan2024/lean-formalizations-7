module

public import Vienna08.EntropyStationarity

@[expose] public section

open Set Matrix Filter
open scoped BigOperators ComplexOrder Topology

namespace Vienna08

noncomputable def tiltedBase (ρ : Operator) (t : ℝ) (y q : Coord) : ℝ :=
  t * entropyObjective ρ q - dot y q

noncomputable def tiltedObjective (ρ : Operator) (t : ℝ) (y q : Coord) : ℝ :=
  -logDet (affineState pauliBasis q) -
    logDet (partialTranspose (affineState pauliBasis q)) +
    t * entropyObjective ρ q - dot y q

theorem tiltedObjective_eq_barrier {ρ : Operator} {t : ℝ} {y q : Coord}
    (hq : q ∈ strictDomain pauliBasis) :
    tiltedObjective ρ t y q = barrierObjective (tiltedBase ρ t y) 1 q := by
  rw [barrierObjective_eq hq]
  unfold tiltedObjective tiltedBase
  ring

theorem continuous_dot_left_fixed (y : Coord) : Continuous (dot y) := by
  unfold dot
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i)

theorem tiltedBase_lower_bound {ρ : Operator} (hρ : ρ.PosSemidef) {t : ℝ}
    (ht : 0 ≤ t) {y q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    -(8 * ∑ i, |y i|) ≤ tiltedBase ρ t y q := by
  have hbound : dot y q ≤ ∑ i, 8 * |y i| := by
    unfold dot
    apply Finset.sum_le_sum
    intro i _
    calc
      y i * q i ≤ |y i * q i| := le_abs_self _
      _ = |y i| * |q i| := abs_mul _ _
      _ ≤ |y i| * 8 := mul_le_mul_of_nonneg_left (strictDomain_coordinate_bound hq i) (abs_nonneg _)
      _ = 8 * |y i| := mul_comm _ _
  rw [← Finset.mul_sum] at hbound
  have hf := mul_nonneg ht (entropyObjective_nonneg hρ hq)
  unfold tiltedBase
  linarith

theorem exists_min_tiltedObjective {ρ : Operator} (hρ : ρ.PosSemidef) {t : ℝ}
    (ht : 0 ≤ t) (y : Coord) :
    ∃ q ∈ strictDomain pauliBasis, IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) q := by
  have hc : ContinuousOn (tiltedBase ρ t y) (strictDomain pauliBasis) :=
    (continuousOn_const.mul (entropyObjective_continuousOn ρ)).sub
      (continuous_dot_left_fixed y).continuousOn
  obtain ⟨q,hq,hmin⟩ := exists_min_barrierObjective hc (show (0 : ℝ) < 1 by norm_num)
    (fun _ hx => tiltedBase_lower_bound hρ ht hx)
  refine ⟨q,hq,?_⟩
  intro x hx
  change tiltedObjective ρ t y q ≤ tiltedObjective ρ t y x
  rw [tiltedObjective_eq_barrier hq, tiltedObjective_eq_barrier hx]
  exact hmin hx

theorem hasDerivAt_tiltedObjective_line {ρ : Operator} {t : ℝ} {y q : Coord}
    (hq : q ∈ strictDomain pauliBasis) (v : Coord) :
    let A := affineState pauliBasis q
    let V := chartDirection pauliBasis v;
    HasDerivAt (fun s : ℝ => tiltedObjective ρ t y (q + s • v))
      (-(dLog A V).trace.re + -(dLog (partialTranspose A) (partialTranspose V)).trace.re +
        t * -(ρ * dLog A V).trace.re - dot y v) 0 := by
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  let P := fun s : ℝ => q + s • v
  have hP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have hp0 : P 0 = q := by simp [P]
  have ht : Tendsto P (𝓝 0) (𝓝 q) := hp0 ▸ hP.continuousAt.tendsto
  have hnear : ∀ᶠ s in 𝓝 0, P s ∈ strictDomain pauliBasis := ht (strictPauliDomain_open.mem_nhds hq)
  have hline₁ : ∀ᶠ s : ℝ in 𝓝 0, (A + s • V).PosDef := hnear.mono fun s hs => by
    have hh : (affineState pauliBasis (q + s • v)).PosDef :=
      positiveDefinite_iff_matrix.mp hs.1
    rwa [affineState_add_direction] at hh
  have hline₂ : ∀ᶠ s : ℝ in 𝓝 0, (partialTranspose A + s • partialTranspose V).PosDef :=
    hnear.mono fun s hs => by
      have hh : (partialTranspose (affineState pauliBasis (q + s • v))).PosDef :=
        positiveDefinite_iff_matrix.mp hs.2
      rwa [affineState_add_direction, partialTranspose_add_direction] at hh
  have hA := positiveDefinite_iff_matrix.mp hq.1
  have hT := positiveDefinite_iff_matrix.mp hq.2
  have hdot (s : ℝ) : dot y (P s) = dot y q + s * dot y v := by
    unfold dot P
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (y _) s, ← Finset.mul_sum]
  have dF := (hasDerivAt_traceLog hA ρ V).neg.const_mul t
  have d₁ := hasDerivAt_negLogDet_line hA hline₁
  have d₂ := hasDerivAt_negLogDet_line hT hline₂
  have d₃ : HasDerivAt (fun s : ℝ => dot y (P s)) (dot y v) 0 := by
    have dh : HasDerivAt (fun s : ℝ => dot y q + s * dot y v) (dot y v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dot y v)).const_add (dot y q)
    exact dh.congr_of_eventuallyEq (Eventually.of_forall hdot)
  let F := fun s => tiltedObjective ρ t y (P s)
  have dd : HasDerivAt F
      (-(dLog A V).trace.re + -(dLog (partialTranspose A) (partialTranspose V)).trace.re +
        t * -(ρ * dLog A V).trace.re - dot y v) 0 := by
    apply (((d₁.add d₂).add dF).sub d₃).congr_of_eventuallyEq
    filter_upwards with s
    change tiltedObjective ρ t y (q + s • v) =
      -logDet (A + s • V) + -logDet (partialTranspose A + s • partialTranspose V) +
      t * (-traceLog ρ (A + s • V)) - dot y (P s)
    unfold tiltedObjective entropyObjective
    rw [affineState_add_direction, partialTranspose_add_direction]
    rfl
  exact dd

theorem tiltedObjective_stationary {ρ : Operator} {t : ℝ} {y q : Coord}
    (hq : q ∈ strictDomain pauliBasis)
    (hmin : IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) q)
    (v : Coord) :
    let A := affineState pauliBasis q
    let V := chartDirection pauliBasis v;
    -(dLog A V).trace.re - (dLog (partialTranspose A) (partialTranspose V)).trace.re -
      t * (ρ * dLog A V).trace.re = dot y v := by
  let F := fun s : ℝ => tiltedObjective ρ t y (q + s • v)
  have hP : Continuous (fun s : ℝ => q + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hT : Tendsto (fun s : ℝ => q + s • v) (𝓝 0) (𝓝 q) := by
    simpa using (hP.continuousAt (x := (0 : ℝ))).tendsto
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, q + s • v ∈ strictDomain pauliBasis :=
    hT (strictPauliDomain_open.mem_nhds hq)
  have hlocal : IsLocalMin F 0 := by
    change ∀ᶠ s in 𝓝 0, F 0 ≤ F s
    filter_upwards [hnear] with s hs
    have h : tiltedObjective ρ t y q ≤ tiltedObjective ρ t y (q + s • v) := hmin hs
    simpa [F] using h
  have hz := (hasDerivAt_tiltedObjective_line (ρ := ρ) (t := t) (y := y) hq v).deriv.symm.trans
    hlocal.deriv_eq_zero
  dsimp at hz ⊢
  linarith

noncomputable def tiltedPenalty (y q : Coord) : ℝ :=
  -logDet (affineState pauliBasis q) -
    logDet (partialTranspose (affineState pauliBasis q)) - dot y q

theorem tiltedPenalty_bddBelow (y : Coord) :
    ∃ L : ℝ, ∀ q ∈ strictDomain pauliBasis, L ≤ tiltedPenalty y q := by
  obtain ⟨M, hM, hMb⟩ := determinantProduct_upper
  refine ⟨-Real.log M - 8 * ∑ i, |y i|,?_⟩
  intro q hq
  have hd := tiltedBase_lower_bound (ρ := (0 : Operator)) Matrix.PosSemidef.zero
    (t := 0) le_rfl (y := y) hq
  simp only [tiltedBase, zero_mul, zero_sub] at hd
  have hk := (Real.log_le_log_iff (determinantProduct_pos hq) hM).mpr (hMb q hq)
  have h := barrierObjective_eq hq (fun _ => 0) 1
  simp only [barrierObjective, one_mul, zero_sub] at h
  unfold tiltedPenalty
  linarith

theorem tilted_value_le {ρ : Operator} {t L : ℝ} (ht : 0 < t) {y q x : Coord}
    (hq : q ∈ strictDomain pauliBasis) (hx : x ∈ strictDomain pauliBasis)
    (hL : L ≤ tiltedPenalty y q)
    (hmin : IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) q) :
    entropyObjective ρ q ≤ entropyObjective ρ x + (tiltedPenalty y x - L) / t := by
  have hm : tiltedObjective ρ t y q ≤ tiltedObjective ρ t y x := hmin hx
  have he (z : Coord) : tiltedObjective ρ t y z =
      t * entropyObjective ρ z + tiltedPenalty y z := by
    unfold tiltedObjective tiltedPenalty
    ring
  rw [he, he] at hm
  apply (sub_le_iff_le_add').mp
  apply (le_div_iff₀ ht).mpr
  linear_combination hm + hL

theorem tendsto_tilted_values {ρ : Operator} {L : ℝ} (y : Coord) (q : ℝ → Coord)
    (hlow : ∀ x ∈ strictDomain pauliBasis, L ≤ entropyObjective ρ x)
    (hnear : ∀ u > L, ∃ x ∈ strictDomain pauliBasis, entropyObjective ρ x < u)
    (hmin : ∀ t > 0, q t ∈ strictDomain pauliBasis ∧
      IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) (q t)) :
    Tendsto (fun t => entropyObjective ρ (q t)) atTop (𝓝 L) := by
  obtain ⟨B,hB⟩ := tiltedPenalty_bddBelow y
  have hpos : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop 0
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hpos] with t ht
    exact ha.trans_le (hlow _ (hmin t ht).1)
  · intro a ha
    obtain ⟨x,hx,hxL⟩ := hnear a ha
    have hv : Tendsto (fun t : ℝ => entropyObjective ρ x + (tiltedPenalty y x - B) / t)
        atTop (𝓝 (entropyObjective ρ x)) := by
      simpa only [div_eq_mul_inv, mul_zero, add_zero] using
        (tendsto_const_nhds (x := entropyObjective ρ x)).add
          ((tendsto_const_nhds (x := tiltedPenalty y x - B)).mul tendsto_inv_atTop_zero)
    filter_upwards [hpos, hv.eventually (eventually_lt_nhds hxL)] with t ht hvt
    exact (tilted_value_le ht (hmin t ht).1 hx (hB _ (hmin t ht).1) (hmin t ht).2).trans_lt hvt

theorem tilted_cluster_minimizes {ρ : Operator} (hρ : ρ.PosSemidef) {L : ℝ}
    (y : Coord) (q : ℝ → Coord)
    (hlow : ∀ x ∈ pptPauliDomain, (L : EReal) ≤ extendedEntropyObjective ρ x)
    (hnear : ∀ u > L, ∃ x ∈ strictDomain pauliBasis, entropyObjective ρ x < u)
    (hmin : ∀ t > 0, q t ∈ strictDomain pauliBasis ∧
      IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) (q t))
    {z : Coord} (hz : z ∈ pptPauliDomain) (hCl : MapClusterPt z atTop q) :
    IsMinOn (extendedEntropyObjective ρ) pptPauliDomain z := by
  have hsub : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  have hlow' (x : Coord) (hx : x ∈ strictDomain pauliBasis) : L ≤ entropyObjective ρ x := by
    have h := hlow x (hsub hx)
    rw [extendedEntropyObjective_strict hρ hx.1] at h
    exact EReal.coe_le_coe_iff.mp h
  have hv := tendsto_tilted_values y q hlow' hnear hmin
  have hpos : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop 0
  have hmem : ∀ᶠ t : ℝ in atTop, q t ∈ pptPauliDomain :=
    hpos.mono fun t ht => hsub (hmin t ht).1
  have heq : (fun t => (entropyObjective ρ (q t) : EReal)) =ᶠ[atTop]
      extendedEntropyObjective ρ ∘ q :=
    hpos.mono fun t ht => (extendedEntropyObjective_strict hρ (hmin t ht).1.1).symm
  have hv' : Tendsto (extendedEntropyObjective ρ ∘ q) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hv).congr' heq
  have hz' := mapClusterPt_min_of_objective_tendsto
    ((lowerSemicontinuous_extendedEntropyObjective ρ).lowerSemicontinuousOn pptPauliDomain)
    hz hmem hv' hCl
  exact fun x hx => hz'.trans (hlow x hx)

end Vienna08
