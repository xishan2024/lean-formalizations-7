module

public import Vienna08.EntropyBoundary
public import Vienna08.DomainClosure

@[expose] public section

open Matrix Set Filter
open scoped BigOperators Topology ComplexOrder

namespace Vienna08

theorem mixWithCenter_spectral {A : Operator} (hA : A.IsHermitian) (t : ℝ) :
    mixWithCenter t A = Unitary.conjStarAlgAut ℂ Operator hA.eigenvectorUnitary
      (Matrix.diagonal fun i => (((1 - t) * hA.eigenvalues i + t / 4 : ℝ) : ℂ)) := by
  let φ := Unitary.conjStarAlgAut ℂ Operator hA.eigenvectorUnitary
  let D : Operator := Matrix.diagonal fun i => (hA.eigenvalues i : ℂ)
  have hspec : A = φ D := hA.spectral_theorem
  have hcenter : maximallyMixed = φ ((1 / 4 : ℂ) • (1 : Operator)) := by
    rw [map_smul, map_one]
    ext i j
    by_cases hij : i = j <;> simp [maximallyMixed, hij]
  unfold mixWithCenter
  conv_lhs => rw [hspec, hcenter]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [← map_smul, ← map_smul, ← map_add]
  apply congrArg φ
  ext i j
  by_cases hij : i = j
  · subst j
    push_cast
    simp [D, div_eq_mul_inv]
  · simp [D, hij]

theorem entropyObjective_depolarized_spectral {ρ : Operator} {q : Coord}
    (hq : q ∈ pptPauliDomain) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    entropyObjective ρ ((1 - t) • q) =
      ∑ i : Basis, -Real.log ((1 - t) *
        (hermitian_iff_matrix.mp (affinePauli_hermitian q)).eigenvalues i + t / 4) *
        (((((hermitian_iff_matrix.mp (affinePauli_hermitian q)).eigenvectorUnitary :
          Operator)ᴴ) * ρ * ((hermitian_iff_matrix.mp (affinePauli_hermitian q)).eigenvectorUnitary :
          Operator)) i i).re := by
  let A := affineState pauliBasis q
  let hH := hermitian_iff_matrix.mp (affinePauli_hermitian q)
  let U : Operator := hH.eigenvectorUnitary
  let s : Basis → ℝ := fun i => (1 - t) * hH.eigenvalues i + t / 4
  let d : Basis → ℂ := fun i => (Real.log (s i) : ℂ)
  have hs (i : Basis) : 0 < s i :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht1) ((positiveSemidefinite_iff_matrix.mp hq.1.1).eigenvalues_nonneg i))
      (by positivity)
  have hd : (Matrix.diagonal fun i => (s i : ℂ)).PosDef :=
    Matrix.PosDef.diagonal (fun i => Complex.pos_iff.mpr ⟨hs i, rfl⟩)
  have ha := positiveDefinite_iff_matrix.mp (mixWithCenter_positiveDefinite hq.1.1 ht ht1)
  have he := mixWithCenter_spectral hH t
  rw [he] at ha
  unfold entropyObjective traceLog
  rw [affineState_smul_withCenter, he, resolventLog_conj hH.eigenvectorUnitary hd ha,
    resolventLog_diagonal s hs, Unitary.conjStarAlgAut_apply]
  change -(ρ * (U * Matrix.diagonal d * Uᴴ)).trace.re =
    ∑ i : Basis, -Real.log (s i) * ((Uᴴ * ρ * U) i i).re
  have htrace : (ρ * (U * Matrix.diagonal d * Uᴴ)).trace =
      (Uᴴ * ρ * U * Matrix.diagonal d).trace := by
    calc
      _ = ((ρ * U * Matrix.diagonal d) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (ρ * U * Matrix.diagonal d)).trace :=
        Matrix.trace_mul_comm (ρ * U * Matrix.diagonal d) Uᴴ
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htrace]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_diagonal, Complex.re_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [d, Complex.mul_re, mul_comm]

theorem tendsTo_depolarizedEntropy {ρ : Operator} {q : Coord}
    (hq : q ∈ pptPauliDomain)
    (hzero : ∀ i : Basis, (hermitian_iff_matrix.mp (affinePauli_hermitian q)).eigenvalues i = 0 →
      ((((hermitian_iff_matrix.mp (affinePauli_hermitian q)).eigenvectorUnitary :
        Operator)ᴴ * ρ * ((hermitian_iff_matrix.mp (affinePauli_hermitian q)).eigenvectorUnitary :
        Operator)) i i).re = 0) :
    Tendsto (fun t : ℝ => entropyObjective ρ ((1 - t) • q)) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i : Basis, -Real.log ((hermitian_iff_matrix.mp (affinePauli_hermitian q)).eigenvalues i) *
        ((((hermitian_iff_matrix.mp (affinePauli_hermitian q)).eigenvectorUnitary :
          Operator)ᴴ * ρ * ((hermitian_iff_matrix.mp (affinePauli_hermitian q)).eigenvectorUnitary :
          Operator)) i i).re)) := by
  let hH := hermitian_iff_matrix.mp (affinePauli_hermitian q)
  let U : Operator := hH.eigenvectorUnitary
  let w : Basis → ℝ := fun i => ((Uᴴ * ρ * U) i i).re
  let ψ : ℝ → Basis → ℝ := fun t i =>
    -Real.log ((1-t) * hH.eigenvalues i + t / 4) * w i
  have hterm (i : Basis) : Tendsto (fun t => ψ t i) (𝓝[>] (0 : ℝ))
      (𝓝 (-Real.log (hH.eigenvalues i) * w i)) := by
    by_cases h : hH.eigenvalues i = 0
    · have hw : w i = 0 := hzero i h
      simp [ψ, hw]
    · have hφ : Tendsto (fun t : ℝ => (1-t) * hH.eigenvalues i + t/4)
          (𝓝[>] (0 : ℝ)) (𝓝 (hH.eigenvalues i)) := by
        have hc : Continuous (fun t : ℝ => (1-t) * hH.eigenvalues i + t/4) := by fun_prop
        simpa using hc.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
      exact (((Real.continuousAt_log h).tendsto.comp hφ).neg).mul tendsto_const_nhds
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hterm i)
  apply hsum.congr'
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hpos, hlt] with t ht ht1
  exact (entropyObjective_depolarized_spectral (ρ := ρ) hq ht ht1.le).symm

theorem tendsto_entropy_of_finite_extended {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ pptPauliDomain) {L : ℝ}
    (hfinite : extendedEntropyObjective ρ q = (L : EReal)) :
    Tendsto (fun t : ℝ => entropyObjective ρ ((1 - t) • q)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  let hH := hermitian_iff_matrix.mp (affinePauli_hermitian q)
  let U : Operator := hH.eigenvectorUnitary
  let w : Basis → ℝ := fun i => ((Uᴴ * ρ * U) i i).re
  have hzero (i : Basis) (hi : hH.eigenvalues i = 0) : w i = 0 := by
    have hn : 0 ≤ w i := spectral_weight_nonneg hρ hH i
    by_contra h
    have hp : 0 < w i := lt_of_le_of_ne hn (Ne.symm h)
    have bad := extendedEntropy_top_of_positive_kernel_weight hρ hq.1 hH hi hp
    rw [hfinite] at bad
    exact (EReal.coe_ne_top L) bad
  have hv := extendedEntropy_finite_of_zero_kernel_weights hρ hq.1 hH hzero
  rw [hfinite] at hv
  have hL : L = ∑ i : Basis, -Real.log (hH.eigenvalues i) * w i := EReal.coe_eq_coe_iff.mp hv
  rw [hL]
  exact tendsTo_depolarizedEntropy hq hzero

theorem strict_approximant_of_finite_extended {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ pptPauliDomain) {L : ℝ}
    (hfinite : extendedEntropyObjective ρ q = (L : EReal)) {u : ℝ} (hu : L < u) :
    ∃ x ∈ strictDomain pauliBasis, entropyObjective ρ x < u := by
  have hm := (tendsto_entropy_of_finite_extended hρ hq hfinite).eventually (eventually_lt_nhds hu)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hl : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hall := hp.and (hl.and hm)
  obtain ⟨t, ht, ht1, hobj⟩ := hall.exists
  refine ⟨(1-t) • q, ?_, hobj⟩
  change positiveDefinite (affineState pauliBasis ((1 - t) • q)) ∧
    positiveDefinite (partialTranspose (affineState pauliBasis ((1 - t) • q)))
  rw [affineState_smul_withCenter]
  exact (mixWithCenter_strictPPT hq ht ht1.le).2

end Vienna08
