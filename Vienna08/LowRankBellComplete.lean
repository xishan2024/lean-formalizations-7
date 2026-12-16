module
public import Vienna08.LowRankBellActualJacobian
public import Vienna08.LowRankBellCanonicalCenter
public import Vienna08.LowRankBellCanonicalMatch
public import Vienna08.LowRankBellImplicitBranch
public import Vienna08.LowRankBellBranchDecay

@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 4200
set_option maxHeartbeats 2500000

theorem lowRankBell_canonical_match_near_zero {z y : Coord} {u : ℝ}
    {k : lowRankBellTangential} {v : lowRankBellTransverse}
    (hz : z+lowRankBellTanDir k ∈ lowRankBellLimitFaceInterior) (hu : 0 < u) :
    ∀ᶠ p : (ℝ × Coord) × LowRankBellUnknown in 𝓝 ((0,y),u,k,v), 0 < p.1.1 →
      lowRankBellSystemR z p = 0 →
      inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) p.1.2 (p.1.1⁻¹) =
        lowRankBellChart z p.1.1 p.2 := by
  let p0 : (ℝ × Coord) × LowRankBellUnknown := ((0,y),u,k,v)
  let q := fun p : (ℝ × Coord) × LowRankBellUnknown => lowRankBellChart z p.1.1 p.2
  let b := z+lowRankBellTanDir k
  have hq0 : q p0 = b := by simp [q,p0,b,lowRankBellChart,lowRankBellScaledCoordinates]
  have hqc : Continuous q := (lowRankBell_chart_joint_contDiff (n := 1) z).continuous
  have hqt : Tendsto q (𝓝 p0) (𝓝 b) := hq0 ▸ hqc.continuousAt.tendsto
  have hAc : ∀ᶠ p in 𝓝 p0, (affineState pauliBasis (q p)).PosDef := by
    have hh : ∀ᶠ p in 𝓝 p0, q p ∈ positivePauliDomain :=
      hqt (positivePauliDomain_open.mem_nhds (positiveDefinite_iff_matrix.mpr hz.2.1))
    exact hh.mono (fun _ h => positiveDefinite_iff_matrix.mp h)
  have hCa : (lowRankBellCompletedCompression b).PosDef := by
    rw [lowRankBell_completed_compression_at_face hz.1]
    exact hz.2.2
  have hCc : ∀ᶠ p in 𝓝 p0, (lowRankBellPTCompression (q p)).PosDef := by
    have hh : ∀ᶠ p in 𝓝 p0, positiveDefinite (lowRankBellCompletedCompression (q p)) :=
      hqt (lowRankBell_completedCompression_open.mem_nhds (positiveDefinite_iff_matrix.mpr hCa))
    exact hh.mono (fun _ h => lowRankBell_compression_pd_of_completed (positiveDefinite_iff_matrix.mp h))
  let M : ((ℝ × Coord) × LowRankBellUnknown) →L[ℝ] lowRankBellTangential :=
    (ContinuousLinearMap.fst ℝ lowRankBellTangential lowRankBellTransverse).comp
      ((ContinuousLinearMap.snd ℝ ℝ (lowRankBellTangential × lowRankBellTransverse)).comp
        (ContinuousLinearMap.snd ℝ (ℝ × Coord) LowRankBellUnknown))
  have hMt : Tendsto (fun p : (ℝ × Coord) × LowRankBellUnknown => p.2.2.1) (𝓝 p0) (𝓝 k) :=
    (ContinuousLinearMap.continuous (R₁ := ℝ) (R₂ := ℝ) (M₁ := (ℝ × Coord) × LowRankBellUnknown)
      (M₂ := lowRankBellTangential) M).continuousAt.tendsto
  have hzN : ∀ᶠ p : (ℝ × Coord) × LowRankBellUnknown in 𝓝 p0,
      z+lowRankBellTanDir p.2.2.1 ∈ lowRankBellLimitFaceInterior :=
    hMt (lowRankBell_tangent_neighborhood_from hz)
  let U := lowRankBellExpand z ∘ lowRankBellSystemSwap
  let S := lowRankBellRegularFactor ∘ U
  have hU : ContDiff ℝ 1 U :=
    (lowRankBell_expand_contDiff (n := 1) z).comp
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (ℝ × Coord) × LowRankBellUnknown)
        (F := LowRankBellSystemInput) (n := 1) lowRankBellSystemSwap)
  have hDet : (lowRankBellPTCompression (lowRankBellRegularQ (U p0))).det ≠ 0 := by
    change (lowRankBellPTCompression (q p0)).det ≠ 0
    rw [hq0]
    exact (lowRankBell_pt_compression_pd_on_face hz).det_pos.ne'
  have hS : ContinuousAt S p0 :=
    ((lowRankBell_regularFactor_contDiffAt (n := 1) (U p0) hDet).comp p0 hU.contDiffAt).continuousAt
  have hS0 : S p0 = u := by
    change lowRankBellRegularFactor (0,y,b,u,v) = u
    simp [lowRankBellRegularFactor]
  have hSc : ∀ᶠ p in 𝓝 p0, 0 < S p := by
    exact Filter.Tendsto.eventually_lt (f := fun _ => (0 : ℝ)) (g := S)
      tendsto_const_nhds hS.tendsto (hS0.symm ▸ hu)
  filter_upwards [hAc,hCc,hzN,hSc] with p hpA hpD hpz hpS hσ hR
  have hqPT : (partialTranspose (affineState pauliBasis (q p))).PosDef :=
    lowRankBell_scaled_pt_pd hpz.1 hσ p.2.1 p.2.2.2 hpD hpS
  have hqStrict : q p ∈ strictDomain pauliBasis :=
    ⟨positiveDefinite_iff_matrix.mpr hpA,positiveDefinite_iff_matrix.mpr hqPT⟩
  exact (lowRankBell_canonical_zero_matches hσ hpz hqStrict hR).symm

theorem lowRankBell_actual_inverse_time_branches (y : Coord) :
    ∃ Q : ℝ × Coord → Coord, ContDiffAt ℝ 1 Q (0,y) ∧
      ∀ᶠ p : ℝ × Coord in 𝓝 (0,y), 0 < p.1 →
        inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) p.2 (p.1⁻¹) = Q p := by
  obtain ⟨z,hz,v,hm,hR0⟩ := lowRankBell_exists_canonical_zero y
  let x0 : LowRankBellUnknown := (1/2,0,v)
  let p0 : (ℝ × Coord) × LowRankBellUnknown := ((0,y),x0)
  have hz0 : z+lowRankBellTanDir (0 : lowRankBellTangential) ∈ lowRankBellLimitFaceInterior := by
    rw [show lowRankBellTanDir (0 : lowRankBellTangential) = 0 from rfl,add_zero]
    exact hz
  have hu : 0 < (1/2 : ℝ) := by norm_num
  have hC : ContDiffAt ℝ 1 (lowRankBellSystemR z) p0 :=
    (lowRankBell_canonicalResidual_contDiffAt (z0 := z) (x := (y,x0)) hz0 hu).comp p0
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (ℝ × Coord) × LowRankBellUnknown)
        (F := LowRankBellSystemInput) (n := 1) lowRankBellSystemSwap).contDiffAt
  have hJ := lowRankBell_actualJacobian_invertible (y := y) (v := v) hz hu
  letI : FiniteDimensional ℝ LowRankBellSystemOutput :=
    LinearEquiv.finiteDimensional (K := ℝ) (V := LowRankBellUnknown) (V₂ := LowRankBellSystemOutput)
      (Classical.choose hJ).toLinearEquiv
  letI : CompleteSpace LowRankBellSystemOutput := FiniteDimensional.complete ℝ LowRankBellSystemOutput
  exact lowRankBell_inverse_time_branch_of_regular_zero (Y := LowRankBellSystemOutput)
    (z0 := z) (y0 := y) (x0 := x0) (R := lowRankBellSystemR z) hC hR0
    hJ (lowRankBell_canonical_match_near_zero (y := y) (v := v) hz0 hu)

theorem lowRankBell_actual_product_L1 (i : Fin 15) :
    IntegrableOn
      (fun z : ℝ × Coord => deriv (inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) z.2) z.1 i)
      (Ioi 0 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  obtain ⟨C,T,hC,hT,hd⟩ := lowRank_uniform_inverse_sq_of_branches
    (lowRankSchmidtPure_psd (1/2) (1/2)) (fun y _ => lowRankBell_actual_inverse_time_branches y)
  exact lowRankBell_l1_of_uniform_inverse_sq_speed hC hT hd i

theorem manuscriptWeight_separable_reconstruction_of_Bell :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy lowRankBellInput) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight lowRankBellInput x i) /
        ((volume : Measure Coord) initialTiltBall).toReal = pauliCoordinates A i :=
  lowRankBell_reconstruction_of_inverse_time_branches (fun y _ => lowRankBell_actual_inverse_time_branches y)

#print axioms lowRankBell_actual_product_L1
#print axioms manuscriptWeight_separable_reconstruction_of_Bell
end Vienna08
