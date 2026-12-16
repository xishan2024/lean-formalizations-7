module
public import Vienna08.RepeatedOptimizerContinuity
public import Vienna08.CompactAffineOptimizer
@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder
namespace Vienna08
set_option maxHeartbeats 1300000

noncomputable def simpleInputSlope : Operator :=
  simpleSpectrumFamily 1 - simpleSpectrumFamily 0

theorem simpleSpectrumFamily_affine_at (t u : ℝ) :
    simpleSpectrumFamily t = simpleSpectrumFamily u + (t-u) • simpleInputSlope := by
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  rcases qubitZeroOrOne i₁ with rfl|rfl <;> rcases qubitZeroOrOne i₂ with rfl|rfl <;>
    rcases qubitZeroOrOne j₁ with rfl|rfl <;> rcases qubitZeroOrOne j₂ with rfl|rfl <;>
    norm_num [simpleInputSlope, simpleSpectrumFamily, rho, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_div] <;> ring

theorem simpleEntropy_affine_at (t u : ℝ) (q : Coord) :
    entropyObjective (simpleSpectrumFamily t) q =
      entropyObjective (simpleSpectrumFamily u) q+(t-u)*entropyObjective simpleInputSlope q := by
  rw [simpleSpectrumFamily_affine_at t u]
  simp [entropyObjective,traceLog,Matrix.add_mul,Matrix.trace_add,Matrix.trace_smul,
    Complex.sub_re,Complex.add_re,Complex.real_smul,Complex.mul_re]
  ring

noncomputable def simpleOptimizer (u : ℝ) : Coord := by
  classical
  exact if h : SimpleParameter u then
    Classical.choose (exists_unique_entropy_minimizer
      (positiveDefinite_iff_matrix.mp (simpleSpectrumFamily_positiveDefinite h))).exists
    else 0

theorem simpleOptimizer_spec {u : ℝ} (hu : SimpleParameter u) :
    simpleOptimizer u ∈ pptPauliDomain ∧
    IsMinOn (extendedEntropyObjective (simpleSpectrumFamily u)) pptPauliDomain (simpleOptimizer u) := by
  classical
  unfold simpleOptimizer
  rw [dite_eq_left hu]
  exact Classical.choose_spec (exists_unique_entropy_minimizer
    (positiveDefinite_iff_matrix.mp (simpleSpectrumFamily_positiveDefinite hu))).exists

theorem simpleOptimizer_positive {u : ℝ} (hu : SimpleParameter u) :
    simpleOptimizer u ∈ positivePauliDomain := by
  obtain ⟨hmem,hmin⟩ := simpleOptimizer_spec hu
  have h0 : (0 : Coord) ∈ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure (strictDomain_zero pauliBasis)
  have hr := positiveDefinite_iff_matrix.mp (simpleSpectrumFamily_positiveDefinite hu)
  apply entropy_finite_implies_positive hr hmem
  apply LT.lt.ne (lt_of_le_of_lt (hmin h0) ?_)
  rw [extendedEntropyObjective_strict hr.posSemidef (strictDomain_zero pauliBasis).1]
  exact EReal.coe_lt_top _

theorem simpleOptimizer_continuousAt {u : ℝ} (hu : SimpleParameter u) :
    ContinuousAt simpleOptimizer u := by
  let ρ := simpleSpectrumFamily u
  let D := pptPauliDomain
  let P := pptPauliDomain ∩ positivePauliDomain
  let f := extendedEntropyObjective ρ
  let a := entropyObjective ρ
  let b := entropyObjective simpleInputSlope
  let δ := min (u/2) ((1/3-u)/2)
  have hδ : 0 < δ := lt_min (by linarith [hu.1]) (by linarith [hu.2])
  have hdu : δ ≤ u/2 := min_le_left _ _
  have hdr : δ ≤ (1/3-u)/2 := min_le_right _ _
  have htneg : SimpleParameter (u-δ) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have htpos : SimpleParameter (u+δ) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hr := positiveDefinite_iff_matrix.mp (simpleSpectrumFamily_positiveDefinite hu)
  have hq := simpleOptimizer_spec hu
  have hf : ∀ q ∈ P, f q = (a q : EReal) := fun q h =>
    extendedEntropyObjective_strict hr.posSemidef h.2
  have hs : ∀ q ∈ P, δ*|b q| ≤ a q := by
    intro q hq'
    have hn := entropyObjective_nonneg_on_positivePPT
      (positiveDefinite_iff_matrix.mp (simpleSpectrumFamily_positiveDefinite htneg)).posSemidef hq'.1 hq'.2
    have hp := entropyObjective_nonneg_on_positivePPT
      (positiveDefinite_iff_matrix.mp (simpleSpectrumFamily_positiveDefinite htpos)).posSemidef hq'.1 hq'.2
    rw [simpleEntropy_affine_at (u-δ) u q, show u-δ-u = -δ by ring,neg_mul,← sub_eq_add_neg] at hn
    rw [simpleEntropy_affine_at (u+δ) u q, show u+δ-u = δ by ring] at hp
    exact affineSlopeBound_of_nonneg hn hp
  obtain ⟨opt,_,huniq⟩ := exists_unique_entropy_minimizer hr
  have huq : ∀ y ∈ D, f y ≤ f (simpleOptimizer u) → y = simpleOptimizer u := by
    intro y hy hle
    exact (huniq y ⟨hy, fun w hw => hle.trans (hq.2 hw)⟩).trans (huniq _ hq).symm
  have hopen : IsOpen {t | SimpleParameter t} := isOpen_Ioo
  have hneigh : ∀ᶠ t in 𝓝 u, t ∈ {t | SimpleParameter t} := hopen.mem_nhds hu
  have he : ∀ᶠ t in 𝓝 u, simpleOptimizer t ∈ P ∧
      IsMinOn (fun w => a w+(t-u)*b w) P (simpleOptimizer t) := by
    filter_upwards [hneigh] with t ht
    have ht' : SimpleParameter t := ht
    obtain ⟨hD,hm⟩ := simpleOptimizer_spec ht'
    have hQ := simpleOptimizer_positive ht'
    refine ⟨⟨hD,hQ⟩,fun w hw => ?_⟩
    have hρ := (positiveDefinite_iff_matrix.mp (simpleSpectrumFamily_positiveDefinite ht')).posSemidef
    have h : extendedEntropyObjective (simpleSpectrumFamily t) (simpleOptimizer t) ≤
      extendedEntropyObjective (simpleSpectrumFamily t) w := hm hw.1
    rw [extendedEntropyObjective_strict hρ hQ,extendedEntropyObjective_strict hρ hw.2] at h
    have he' := EReal.coe_le_coe_iff.mp h
    rw [simpleEntropy_affine_at t u, simpleEntropy_affine_at t u] at he'
    exact he'
  exact affineOptimizer_tendsto pptPauliDomain_compact (fun _ h => h.1)
    ((lowerSemicontinuous_extendedEntropyObjective ρ).lowerSemicontinuousOn D)
    a b u δ hδ hf hs simpleOptimizer ⟨hq.1,simpleOptimizer_positive hu⟩ hq.2 huq he

end Vienna08
