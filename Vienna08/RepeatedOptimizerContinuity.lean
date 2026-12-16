module
public import Vienna08.CompactAffineOptimizer
@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder
namespace Vienna08
set_option maxHeartbeats 1300000

noncomputable def repeatedInputSlope : Operator :=
  repeatedSpectrumFamily 1 - repeatedSpectrumFamily 0

theorem repeatedSpectrumFamily_affine_at (t u : ℝ) :
    repeatedSpectrumFamily t = repeatedSpectrumFamily u + (t-u) • repeatedInputSlope := by
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  rcases qubitZeroOrOne i₁ with rfl|rfl <;> rcases qubitZeroOrOne i₂ with rfl|rfl <;>
    rcases qubitZeroOrOne j₁ with rfl|rfl <;> rcases qubitZeroOrOne j₂ with rfl|rfl <;>
    norm_num [repeatedInputSlope, repeatedSpectrumFamily, rho, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_div] <;> ring

theorem repeatedEntropy_affine_at (t u : ℝ) (q : Coord) :
    entropyObjective (repeatedSpectrumFamily t) q =
      entropyObjective (repeatedSpectrumFamily u) q+(t-u)*entropyObjective repeatedInputSlope q := by
  rw [repeatedSpectrumFamily_affine_at t u]
  simp [entropyObjective,traceLog,Matrix.add_mul,Matrix.trace_add,Matrix.trace_smul,
    Complex.sub_re,Complex.add_re,Complex.real_smul,Complex.mul_re]
  ring

theorem entropyObjective_nonneg_on_positivePPT {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ pptPauliDomain) (hp : q ∈ positivePauliDomain) :
    0 ≤ entropyObjective ρ q := by
  have h := Complex.nonneg_iff.mp (trace_mul_psd_nonneg hρ (neg_resolventLog_psd
    (positiveDefinite_iff_matrix.mp hp) hq.1))
  unfold entropyObjective traceLog
  simpa only [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] using h.1

noncomputable def repeatedOptimizer (u : ℝ) : Coord := by
  classical
  exact if h : RepeatedParameter u then
    Classical.choose (exists_unique_entropy_minimizer
      (positiveDefinite_iff_matrix.mp (repeatedSpectrumFamily_positiveDefinite h))).exists
    else 0

theorem repeatedOptimizer_spec {u : ℝ} (hu : RepeatedParameter u) :
    repeatedOptimizer u ∈ pptPauliDomain ∧
    IsMinOn (extendedEntropyObjective (repeatedSpectrumFamily u)) pptPauliDomain (repeatedOptimizer u) := by
  classical
  unfold repeatedOptimizer
  rw [dite_eq_left hu]
  exact Classical.choose_spec (exists_unique_entropy_minimizer
    (positiveDefinite_iff_matrix.mp (repeatedSpectrumFamily_positiveDefinite hu))).exists

theorem repeatedOptimizer_positive {u : ℝ} (hu : RepeatedParameter u) :
    repeatedOptimizer u ∈ positivePauliDomain := by
  obtain ⟨hmem,hmin⟩ := repeatedOptimizer_spec hu
  have h0 : (0 : Coord) ∈ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure (strictDomain_zero pauliBasis)
  have hr := positiveDefinite_iff_matrix.mp (repeatedSpectrumFamily_positiveDefinite hu)
  apply entropy_finite_implies_positive hr hmem
  apply LT.lt.ne (lt_of_le_of_lt (hmin h0) ?_)
  rw [extendedEntropyObjective_strict hr.posSemidef (strictDomain_zero pauliBasis).1]
  exact EReal.coe_lt_top _

theorem repeatedOptimizer_continuousAt {u : ℝ} (hu : RepeatedParameter u) :
    ContinuousAt repeatedOptimizer u := by
  let ρ := repeatedSpectrumFamily u
  let D := pptPauliDomain
  let P := pptPauliDomain ∩ positivePauliDomain
  let f := extendedEntropyObjective ρ
  let a := entropyObjective ρ
  let b := entropyObjective repeatedInputSlope
  let δ := min (u/2) ((Real.sqrt 3/2-u)/2)
  have hδ : 0 < δ := lt_min (by linarith [hu.1]) (by linarith [hu.2])
  have hdu : δ ≤ u/2 := min_le_left _ _
  have hdr : δ ≤ (Real.sqrt 3/2-u)/2 := min_le_right _ _
  have htneg : RepeatedParameter (u-δ) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have htpos : RepeatedParameter (u+δ) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hr := positiveDefinite_iff_matrix.mp (repeatedSpectrumFamily_positiveDefinite hu)
  have hq := repeatedOptimizer_spec hu
  have hf : ∀ q ∈ P, f q = (a q : EReal) := fun q h =>
    extendedEntropyObjective_strict hr.posSemidef h.2
  have hs : ∀ q ∈ P, δ*|b q| ≤ a q := by
    intro q hq'
    have hn := entropyObjective_nonneg_on_positivePPT
      (positiveDefinite_iff_matrix.mp (repeatedSpectrumFamily_positiveDefinite htneg)).posSemidef hq'.1 hq'.2
    have hp := entropyObjective_nonneg_on_positivePPT
      (positiveDefinite_iff_matrix.mp (repeatedSpectrumFamily_positiveDefinite htpos)).posSemidef hq'.1 hq'.2
    rw [repeatedEntropy_affine_at (u-δ) u q, show u-δ-u = -δ by ring,neg_mul,← sub_eq_add_neg] at hn
    rw [repeatedEntropy_affine_at (u+δ) u q, show u+δ-u = δ by ring] at hp
    exact affineSlopeBound_of_nonneg hn hp
  obtain ⟨opt,_,huniq⟩ := exists_unique_entropy_minimizer hr
  have huq : ∀ y ∈ D, f y ≤ f (repeatedOptimizer u) → y = repeatedOptimizer u := by
    intro y hy hle
    exact (huniq y ⟨hy, fun w hw => hle.trans (hq.2 hw)⟩).trans (huniq _ hq).symm
  have hopen : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  have hneigh : ∀ᶠ t in 𝓝 u, t ∈ {t | RepeatedParameter t} := hopen.mem_nhds hu
  have he : ∀ᶠ t in 𝓝 u, repeatedOptimizer t ∈ P ∧
      IsMinOn (fun w => a w+(t-u)*b w) P (repeatedOptimizer t) := by
    filter_upwards [hneigh] with t ht
    have ht' : RepeatedParameter t := ht
    obtain ⟨hD,hm⟩ := repeatedOptimizer_spec ht'
    have hQ := repeatedOptimizer_positive ht'
    refine ⟨⟨hD,hQ⟩,fun w hw => ?_⟩
    have hρ := (positiveDefinite_iff_matrix.mp (repeatedSpectrumFamily_positiveDefinite ht')).posSemidef
    have h : extendedEntropyObjective (repeatedSpectrumFamily t) (repeatedOptimizer t) ≤
      extendedEntropyObjective (repeatedSpectrumFamily t) w := hm hw.1
    rw [extendedEntropyObjective_strict hρ hQ,extendedEntropyObjective_strict hρ hw.2] at h
    have he' := EReal.coe_le_coe_iff.mp h
    rw [repeatedEntropy_affine_at t u, repeatedEntropy_affine_at t u] at he'
    exact he'
  exact affineOptimizer_tendsto pptPauliDomain_compact (fun _ h => h.1)
    ((lowerSemicontinuous_extendedEntropyObjective ρ).lowerSemicontinuousOn D)
    a b u δ hδ hf hs repeatedOptimizer ⟨hq.1,repeatedOptimizer_positive hu⟩ hq.2 huq he

end Vienna08
