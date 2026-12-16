module

public import Vienna08.DomainOpenness
public import Vienna08.DensityBound

@[expose] public section

open scoped BigOperators Topology
open Set Filter

namespace Vienna08

def pptPauliDomain : Set Coord := {q | isPPT (affineState pauliBasis q)}

theorem affineState_smul_withCenter (B : Fin 15 → Operator) (q : Coord) (t : ℝ) :
    affineState B ((1 - t) • q) = mixWithCenter t (affineState B q) := by
  ext i j
  simp only [affineState, mixWithCenter, maximallyMixed, Matrix.add_apply, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  push_cast
  ring

theorem isClosed_positiveSemidefinite_family {W : Type*} [TopologicalSpace W]
    (A : W → Operator) (hA : ∀ i j, Continuous (fun q => A q i j))
    (hHer : ∀ q, hermitian (A q)) : IsClosed {q | positiveSemidefinite (A q)} := by
  have hEq : {q | positiveSemidefinite (A q)} =
      ⋂ ψ : Basis → ℂ, {q | 0 ≤ expectation (A q) ψ} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, positiveSemidefinite]
    exact ⟨And.right, fun hp => ⟨hHer q, hp⟩⟩
  rw [hEq]
  apply isClosed_iInter
  intro ψ
  have hc : Continuous (fun q => expectation (A q) ψ) :=
    (continuous_expectation_joint A hA).comp (continuous_id.prodMk continuous_const)
  exact isClosed_le continuous_const hc

theorem pptPauliDomain_closed : IsClosed pptPauliDomain := by
  have hEq : pptPauliDomain =
      {q | positiveSemidefinite (affineState pauliBasis q)} ∩
      {q | positiveSemidefinite (partialTranspose (affineState pauliBasis q))} := by
    ext q
    simp only [pptPauliDomain, mem_inter_iff, mem_setOf_eq, isPPT, isDensity, affinePauli_trace,
      true_and, and_true]
  rw [hEq]
  have h := isClosed_positiveSemidefinite_family (affineState pauliBasis)
    (continuous_affineState_entry pauliBasis) affinePauli_hermitian
  exact h.inter (isClosed_positiveSemidefinite_family
    (fun q => partialTranspose (affineState pauliBasis q))
    (fun _ _ => continuous_affineState_entry pauliBasis _ _)
    (fun q => partialTranspose_preserves_hermitian (affinePauli_hermitian q)))

theorem closure_strictPauliDomain : closure (strictDomain pauliBasis) = pptPauliDomain := by
  apply subset_antisymm
  · apply closure_minimal _ pptPauliDomain_closed
    intro q h
    exact ⟨⟨positiveDefinite_positiveSemidefinite h.1, affinePauli_trace q⟩,
      positiveDefinite_positiveSemidefinite h.2⟩
  · intro q hq
    let f : ℝ → Coord := fun t => (1 - t) • q
    have hc : Continuous f := (continuous_const.sub continuous_id).smul continuous_const
    have hT : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 q) := by
      have hc0 : ContinuousAt f (0 : ℝ) := hc.continuousAt
      have h := hc0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
      simpa [f] using h
    apply mem_closure_of_tendsto hT
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hpos,hlt] with t ht hlt1
    have hu := mixWithCenter_strictPPT hq ht hlt1.le
    change positiveDefinite (affineState pauliBasis (f t)) ∧
      positiveDefinite (partialTranspose (affineState pauliBasis (f t)))
    rw [show affineState pauliBasis (f t) = mixWithCenter t (affineState pauliBasis q) from
      affineState_smul_withCenter pauliBasis q t]
    exact hu.2

theorem pptPauliDomain_compact : IsCompact pptPauliDomain := by
  rw [← closure_strictPauliDomain]
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure strictDomain_bounded.closure

end Vienna08
