module
public import Vienna08.LowRankBellComplete
public import Vienna08.LowRankBellTransport
public import Vienna08.LowRankRankOneReduction
public import Vienna08.LowRankPPTReconstruction

@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped ComplexOrder MatrixOrder
namespace Vienna08
set_option maxHeartbeats 1200000

theorem integrableOn_inverseTiltedVelocity_of_rankOne {ρ : Operator}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hr : ρ.rank = 1) (i : Fin 15) :
    IntegrableOn (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 0 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  by_cases hP : isPPT ρ
  · exact integrableOn_inverseTiltedVelocity_of_PPT hP i
  · obtain ⟨U,V,a,b,ha,hb,hab,hEq⟩ := lowRank_rankOne_NPT_schmidt hρ htr hr hP
    subst ρ
    by_cases h : a=b
    · have ha' : a=1/2 := by linarith
      have hb' : b=1/2 := by linarith
      subst a
      subst b
      exact lowRankBell_local_l1_of_inverse_time_branches U V lowRankBell_actual_inverse_time_branches i
    · exact integrableOn_inverseTiltedVelocity_of_localUnequalSchmidt U V ha hb hab h i

theorem manuscriptWeight_separable_reconstruction_of_rankOne {ρ : Operator}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hr : ρ.rank = 1) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy ρ) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) /
        ((volume : Measure Coord) initialTiltBall).toReal = pauliCoordinates A i := by
  by_cases hP : isPPT ρ
  · exact manuscriptWeight_separable_reconstruction_of_PPT hP
  · obtain ⟨U,V,a,b,ha,hb,hab,hEq⟩ := lowRank_rankOne_NPT_schmidt hρ htr hr hP
    by_cases h : a=b
    · have ha' : a=1/2 := by linarith
      have hb' : b=1/2 := by linarith
      rw [hEq,ha',hb']
      exact lowRankBell_local_reconstruction_of_inverse_time_branches U V
        lowRankBell_actual_inverse_time_branches
    · rw [hEq]
      exact manuscriptWeight_separable_reconstruction_of_localUnequalSchmidt U V ha hb hab h

#print axioms integrableOn_inverseTiltedVelocity_of_rankOne
#print axioms manuscriptWeight_separable_reconstruction_of_rankOne
end Vienna08
