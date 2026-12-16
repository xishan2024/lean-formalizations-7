module

public import Vienna08.TiltedFullRankReconstruction
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology BigOperators ComplexOrder Interval ENNReal

namespace Vienna08
set_option maxHeartbeats 900000

theorem tiltedAverage_coord_tendsto_of_integrable {ρ : Operator} (hρ : ρ.PosSemidef)
    (i : Fin 15) (hvel : IntegrableOn
      (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi (0 : ℝ) ×ˢ initialTiltBall)
      ((volume : Measure ℝ).prod (volume : Measure Coord))) :
    Tendsto (fun b : ℝ => ∫ y in initialTiltBall, inverseTiltedPath hρ y b i) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), ∫ y in initialTiltBall,
        deriv (inverseTiltedPath hρ y) t i)) := by
  let V := fun p : ℝ × Coord => deriv (inverseTiltedPath hρ p.2) p.1 i
  let m := (volume : Measure ℝ).restrict (Ioi 0)
  let n := (volume : Measure Coord).restrict initialTiltBall
  have hV : Integrable V (m.prod n) := by
    dsimp only [m,n]
    rw [Measure.prod_restrict]
    exact hvel
  let H := fun t : ℝ => ∫ y, V (t,y) ∂n
  have hH : IntegrableOn H (Ioi 0) := hV.integral_prod_left
  have hf (b : ℝ) (hb : 0 ≤ b) :
      (∫ t in (0 : ℝ)..b, H t) = ∫ y, inverseTiltedPath hρ y b i ∂n := by
    have hW : Integrable V (((volume : Measure ℝ).restrict (uIoc 0 b)).prod n) := by
      dsimp only [n]
      rw [Measure.prod_restrict, uIoc_of_le hb]
      exact hvel.mono_set (prod_mono (fun _ hx => hx.1) Subset.rfl)
    rw [intervalIntegral_integral_swap hW]
    have hpoint : ∀ᵐ y ∂n,
        (∫ t in (0 : ℝ)..b, V (t,y)) =
          inverseTiltedPath hρ y b i - inverseTiltedPath hρ y 0 i := by
      filter_upwards [hV.prod_left_ae] with y hy
      let f := fun t => inverseTiltedPath hρ y t i
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
      · intro t ht
        by_cases hp : 0 < t
        · exact ((hasDerivAt_pi.mp (inverseTiltedPath_hasDerivAt hρ y hp)) i).continuousAt.continuousWithinAt
        · have hz : t = 0 := le_antisymm (not_lt.mp hp) ht.1
          subst t
          apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
          apply continuousWithinAt_Ioi_iff_Ici.mp
          exact (continuous_apply i).continuousAt.tendsto.comp
            (inverseTiltedPath_tendsto_zero_right hρ y)
      · intro t ht
        have hd := inverseTiltedPath_hasDerivAt hρ y ht.1
        simpa only [V, hd.deriv] using (hasDerivAt_pi.mp hd) i
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2
          ((show IntegrableOn (fun t => V (t,y)) (Ioi (0 : ℝ)) (volume : Measure ℝ) from hy).mono_set
              (fun _ hx => hx.1))
    rw [integral_congr_ae hpoint]
    have hpath (t : ℝ) : Integrable (fun y => inverseTiltedPath hρ y t i) n :=
      (inverseTiltedPath_coord_continuous hρ t i).continuousOn.integrableOn_compact
        initialTiltBall_compact
    have hzero : (∫ y, inverseTiltedPath hρ y 0 i ∂n) = 0 := by
      simpa only [n, inverseTiltedPath, dite_eq_left (le_refl (0 : ℝ))] using
        initialMinimizer_coord_integral_zero hρ i
    rw [integral_sub (hpath b) (hpath 0), hzero, sub_zero]
  apply (intervalIntegral_tendsto_integral_Ioi 0 hH tendsto_id).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  exact hf b hb

theorem integrable_tiltedCoordinateSlice_of_velocity {ρ : Operator} (hρ : ρ.PosSemidef)
    (i : Fin 15) (hV : IntegrableOn
      (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi (0 : ℝ) ×ˢ initialTiltBall)
      ((volume : Measure ℝ).prod (volume : Measure Coord))) :
    Integrable (fun p : ℝ × Coord => tiltedCoordinateSlice ρ p.1 i p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (strictDomain pauliBasis))) := by
  have hF := aestronglyMeasurable_tiltedCoordinateSlice ρ i
  have hV' : Integrable (fun p : ℝ × Coord => deriv (inverseTiltedPath hρ p.2) p.1 i)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict initialTiltBall)) := by
    rw [Measure.prod_restrict]
    exact hV
  obtain ⟨hsec,hnorm⟩ := (integrable_prod_iff hV'.aestronglyMeasurable).1 hV'
  refine (integrable_prod_iff hF).2 ⟨?_,?_⟩
  · filter_upwards [hsec,ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht hp
    exact (integrableOn_tiltedCoordinateSlice_iff hρ hp i).2 ht
  · refine hnorm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht
    exact integral_norm_tiltedCoordinateSlice hρ ht i


theorem manuscriptWeight_reconstructs_of_integrable {ρ : Operator} (hρ : ρ.PosSemidef)
    (hvel : ∀ i : Fin 15, IntegrableOn
      (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi (0 : ℝ) ×ˢ initialTiltBall)
      ((volume : Measure ℝ).prod (volume : Measure Coord))) :
    ∃ q ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) =
        ((volume : Measure Coord) initialTiltBall).toReal * q i := by
  let B := initialTiltBall
  let n := (volume : Measure Coord).restrict B
  let M := ((volume : Measure Coord) B).toReal
  have hzero : (volume : Measure Coord) B ≠ 0 := initialTiltBall_volume_pos.ne'
  have hfin : (volume : Measure Coord) B ≠ ∞ := (initialTiltBall_compact.measure_lt_top (μ := volume)).ne
  have hM : M ≠ 0 := (ENNReal.toReal_pos hzero hfin).ne'
  let Q := fun i : Fin 15 => (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) / M
  let P := fun t : ℝ => ⨍ y in B, inverseTiltedPath hρ y t
  have hP (t : ℝ) : IntegrableOn (fun y => inverseTiltedPath hρ y t) B volume := by
    apply ContinuousOn.integrableOn_compact initialTiltBall_compact
    exact (continuous_pi fun i => inverseTiltedPath_coord_continuous hρ t i).continuousOn
  have hlim : Tendsto P atTop (𝓝 Q) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have han (t : ℝ) : P t i = (∫ y in B, inverseTiltedPath hρ y t i) / M := by
      change (⨍ y, inverseTiltedPath hρ y t ∂n) i = _
      rw [average_eq]
      have hi := (ContinuousLinearMap.proj i : Coord →L[ℝ] ℝ).integral_comp_comm (hP t)
      change (∫ y, inverseTiltedPath hρ y t i ∂n) =
        (∫ y, inverseTiltedPath hρ y t ∂n) i at hi
      simp only [Pi.smul_apply, smul_eq_mul, ← hi, div_eq_inv_mul]
      simp [n, M, Measure.real]
    simp_rw [han]
    have he := integral_time_tiltedCoordinate_eq_weight hρ i
      (integrable_tiltedCoordinateSlice_of_velocity hρ i (hvel i))
    rw [show Q i = (∫ t in Ioi (0 : ℝ), ∫ y in B,
      deriv (inverseTiltedPath hρ y) t i) / M from by
        unfold Q
        rw [← he] ]
    exact (tiltedAverage_coord_tendsto_of_integrable hρ i (hvel i)).div_const M
  obtain ⟨q,hq,L,hL,hm⟩ := exists_finite_ppt_entropy_minimum hρ
  have hclose (δ : ℝ) (hδ : 0 < δ) :
      Q ∈ pptPauliDomain ∩ {p | extendedEntropyObjective ρ p ≤ ((L+δ : ℝ) : EReal)} := by
    let D := {p ∈ strictDomain pauliBasis | entropyObjective ρ p ≤ L+δ}
    have hD : Convex ℝ D :=
      (entropyObjective_convex hρ).convex_le (L+δ)
    have hsub : closure D ⊆
        pptPauliDomain ∩ {p | extendedEntropyObjective ρ p ≤ ((L+δ : ℝ) : EReal)} := by
      apply closure_minimal _ (pptPauliDomain_closed.inter
        ((lowerSemicontinuous_extendedEntropyObjective ρ).isClosed_preimage _))
      intro p hp
      refine ⟨?_, ?_⟩
      · rw [← closure_strictPauliDomain]
        exact subset_closure hp.1
      · change extendedEntropyObjective ρ p ≤ _
        rw [extendedEntropyObjective_strict hρ hp.1.1]
        exact EReal.coe_le_coe_iff.mpr hp.2
    apply hsub (isClosed_closure.mem_of_tendsto hlim ?_)
    filter_upwards [eventually_ge_atTop (max 1 (248 / δ))] with t ht
    have ht' : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    apply hD.set_average_mem_closure hzero hfin _ (hP t)
    filter_upwards [ae_restrict_mem initialTiltBall_compact.measurableSet] with y hy
    refine ⟨(inverseTiltedPath_min hρ y t ht'.le).1, ?_⟩
    have h := inverseTiltedPath_gap_uniform hρ hq hL ht' hy
    have hδ' : (248 : ℝ) / t ≤ δ := (div_le_iff₀ ht').2 (by
      have := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans ht)
      linarith)
    linarith
  have hQ := (hclose 1 zero_lt_one).1
  refine ⟨Q,hQ,?_,fun i => ?_⟩
  · intro p hp
    change extendedEntropyObjective ρ Q ≤ extendedEntropyObjective ρ p
    have hh : (L : EReal) ≤ extendedEntropyObjective ρ p := by
      rw [← hL]
      exact hm hp
    refine le_trans ?_ hh
    by_contra! hn
    have hne := (EReal.lt_iff_exists_real_btwn.mp hn)
    obtain ⟨r, hr₁, hr₂⟩ := hne
    have hd : 0 < (r : ℝ) - L := by exact sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr₁)
    have he := (hclose ((r : ℝ) - L) hd).2
    rw [show L + ((r : ℝ) - L) = r by ring] at he
    exact (not_lt_of_ge he) hr₂
  · dsimp [Q]
    field_simp
    rfl

theorem manuscriptWeight_separable_reconstruction_rank_three {ρ : Operator} (hρ : ρ.PosSemidef) (hrank : 3 ≤ ρ.rank) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy ρ) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) /
        ((volume : Measure Coord) initialTiltBall).toReal = pauliCoordinates A i := by
  obtain ⟨q,hq,hm,H⟩ := manuscriptWeight_reconstructs_of_integrable hρ
    (integrableOn_inverseTiltedVelocity_rank_three hρ hrank)
  obtain ⟨hs,hm'⟩ := operatorCrossEntropy_separable_min_of_chart hq hm
  refine ⟨affineState pauliBasis q,hs,hm',?_⟩
  intro i
  rw [pauliCoordinates_affinePauli, H i]
  have hn : ((volume : Measure Coord) initialTiltBall).toReal ≠ 0 :=
    (ENNReal.toReal_pos initialTiltBall_volume_pos.ne'
      (initialTiltBall_compact.measure_lt_top (μ := volume)).ne).ne'
  field_simp

end Vienna08
