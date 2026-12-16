module
public import Vienna08.LowRankNPTTwoReconstruction
public import Vienna08.ManuscriptAbsoluteWeight
public import Vienna08.ManuscriptRelativeEntropyValue

@[expose] public section
open Matrix Set MeasureTheory
open scoped ComplexOrder MatrixOrder
namespace Vienna08
set_option maxHeartbeats 900000

/-- Direct operator formula of manuscript equation (16). -/
noncomputable def manuscriptClosestSeparable (ρ : Operator) : Operator :=
  affineState pauliBasis (fun i =>
    (∫ q in strictDomain pauliBasis, manuscriptWeight ρ q i) /
      ((volume : Measure Coord) initialTiltBall).toReal)

/-- Exact full output including componentwise absolute convergence and
attainment of the relative entropy value. -/
theorem manuscriptTheoremOne_of_rankOneVelocity
    (hOne : ∀ {ρ : Operator} (hρ : ρ.PosSemidef), ρ.trace = 1 → ρ.rank = 1 →
      ∀ i : Fin 15, IntegrableOn (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
        (Ioi 0 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)))
    {ρ : Operator} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (∀ i : Fin 15, IntegrableOn (fun q => manuscriptWeight ρ q i) (strictDomain pauliBasis)) ∧
    isSeparable (manuscriptClosestSeparable ρ) ∧
    IsMinOn (operatorCrossEntropy ρ) {A : Operator | isSeparable A} (manuscriptClosestSeparable ρ) ∧
    manuscriptRelativeEntropyOfEntanglement ρ =
      manuscriptRelativeEntropy ρ (manuscriptClosestSeparable ρ) := by
  have hvel : ∀ i : Fin 15, IntegrableOn
      (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 0 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
    by_cases hr2 : 2 ≤ ρ.rank
    · exact integrableOn_inverseTiltedVelocity_of_rank_ge_two hρ htr hr2
    · have hr0 : ρ.rank ≠ 0 := by
        intro hz
        have hbot : LinearMap.range ρ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hz
        obtain ⟨D,hD⟩ := lowRankNPTTwo_mul_factor_iff_range_subset.mpr
          (show LinearMap.range ρ.mulVecLin ≤ LinearMap.range (0:Operator).mulVecLin by
            rw [hbot]; exact bot_le)
        have hz' : ρ=0 := by simpa using hD.symm
        rw [hz',Matrix.trace_zero] at htr
        exact zero_ne_one htr
      exact hOne hρ htr (by omega)
  obtain ⟨q,hq,hm,hIntegral⟩ := manuscriptWeight_reconstructs_of_integrable hρ hvel
  have hM : ((volume : Measure Coord) initialTiltBall).toReal ≠ 0 :=
    (ENNReal.toReal_pos initialTiltBall_volume_pos.ne'
      (initialTiltBall_compact.measure_lt_top (μ := volume)).ne).ne'
  have ht : manuscriptClosestSeparable ρ = affineState pauliBasis q := by
    unfold manuscriptClosestSeparable
    congr 1
    funext i
    rw [hIntegral i]
    field_simp
  obtain ⟨hs,hm⟩ := operatorCrossEntropy_separable_min_of_chart hq hm
  rw [ht]
  exact ⟨fun i => manuscriptWeight_integrable_of_inverseTiltedVelocity hρ i (hvel i),
    hs,hm,manuscriptRelativeEntropyOfEntanglement_eq_minimizer hs hm⟩

#print axioms manuscriptTheoremOne_of_rankOneVelocity
end Vienna08
