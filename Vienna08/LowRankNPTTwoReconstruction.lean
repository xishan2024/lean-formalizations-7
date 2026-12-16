module
public import Vienna08.LowRankNPTTwoAllRankTwo
public import Vienna08.LowRankRankOneReduction
public import Vienna08.LowRankPPTReconstruction
public import Vienna08.TiltedSingularReconstruction

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped ComplexOrder Topology

namespace Vienna08
set_option maxRecDepth 3000
set_option maxHeartbeats 700000

theorem integrableOn_inverseTiltedVelocity_of_rank_ge_two {ρ : Operator} (hρ : ρ.PosSemidef) (htr : ρ.trace=1) (hr : 2 ≤ ρ.rank)
    (i : Fin 15) :
    IntegrableOn (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 0 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  have he : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext x; simp
  rw [he,union_prod]
  apply IntegrableOn.union (integrableOn_inverseTiltedVelocity_originWindow hρ 1 i)
  have hf : IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
    by_cases h : ρ.rank=2
    · exact lowRankNPTTwo_all_rank_two_tail hρ htr h
    · exact integrableOn_inverseTiltedSpeed_tail hρ (by omega)
  have hcont : ContinuousOn
      (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 1 ×ˢ initialTiltBall) := by
    intro z hz
    exact (continuousAt_inverseTiltedVelocity_coord hρ (zero_lt_one.trans hz.1)
      z.2 i).continuousWithinAt
  exact hf.mono' (hcont.aestronglyMeasurable
      (measurableSet_Ioi.prod initialTiltBall_compact.measurableSet))
    (Eventually.of_forall fun z => norm_le_pi_norm _ i)

theorem manuscriptWeight_separable_reconstruction_of_rank_ge_two {ρ : Operator} (hρ : ρ.PosSemidef) (htr : ρ.trace=1) (hr : 2 ≤ ρ.rank) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy ρ) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) /
        ((volume : Measure Coord) initialTiltBall).toReal = pauliCoordinates A i := by
  obtain ⟨q,hq,hm,H⟩ := manuscriptWeight_reconstructs_of_integrable hρ
    (integrableOn_inverseTiltedVelocity_of_rank_ge_two hρ htr hr)
  obtain ⟨hs,hm'⟩ := operatorCrossEntropy_separable_min_of_chart hq hm
  refine ⟨affineState pauliBasis q,hs,hm',?_⟩
  intro i
  rw [pauliCoordinates_affinePauli, H i]
  have hn : ((volume : Measure Coord) initialTiltBall).toReal ≠ 0 :=
    (ENNReal.toReal_pos initialTiltBall_volume_pos.ne'
      (initialTiltBall_compact.measure_lt_top (μ := volume)).ne).ne'
  field_simp

#print axioms integrableOn_inverseTiltedVelocity_of_rank_ge_two
#print axioms manuscriptWeight_separable_reconstruction_of_rank_ge_two


theorem manuscriptWeight_separable_reconstruction_of_nonBell {ρ : Operator}
    (hρ : ρ.PosSemidef) (htr : ρ.trace=1)
    (hBell : ∀ U V : LowRankQubitUnitary,
      ρ ≠ lowRankUnitaryConj (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure (1/2) (1/2))) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy ρ) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) /
        ((volume : Measure Coord) initialTiltBall).toReal = pauliCoordinates A i := by
  by_cases hp : isPPT ρ
  · exact manuscriptWeight_separable_reconstruction_of_PPT hp
  by_cases hr2 : 2 ≤ ρ.rank
  · exact manuscriptWeight_separable_reconstruction_of_rank_ge_two hρ htr hr2
  have hr0 : ρ.rank ≠ 0 := by
    intro hz
    have hbot : LinearMap.range ρ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hz
    obtain ⟨D,hD⟩ := lowRankNPTTwo_mul_factor_iff_range_subset.mpr
      (show LinearMap.range ρ.mulVecLin ≤ LinearMap.range (0:Operator).mulVecLin by rw [hbot]; exact bot_le)
    have hz' : ρ=0 := by simpa using hD.symm
    rw [hz',Matrix.trace_zero] at htr
    exact zero_ne_one htr
  exact lowRank_rankOne_NPT_nonBell_reconstruction hρ htr (by omega) hp hBell

#print axioms manuscriptWeight_separable_reconstruction_of_nonBell

end Vienna08

