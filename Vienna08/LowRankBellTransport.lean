module
public import Vienna08.LowRankBellBranchDecay
public import Vienna08.LowRankLocalUnitaryPath
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped Topology ComplexOrder
namespace Vienna08
set_option maxHeartbeats 1600000

noncomputable def lowRankBell_unitaryCoordLM (T : unitary Operator) : Coord →ₗ[ℝ] Coord where
  toFun := lowRankUnitaryCoord T
  map_add' a b := by
    have h := lowRank_chartDirection_unitaryCoord T (a+b)
    rw [chartDirection_add_real,map_add,← lowRank_chartDirection_unitaryCoord,
      ← lowRank_chartDirection_unitaryCoord,← chartDirection_add_real] at h
    have he := congrArg pauliCoordinates h
    simpa only [lowRank_pauliCoordinates_chartDirection] using he
  map_smul' s a := by
    have h := lowRank_chartDirection_unitaryCoord T (s • a)
    have hM : lowRankUnitaryConj T (s • chartDirection pauliBasis a) =
        s • lowRankUnitaryConj T (chartDirection pauliBasis a) :=
      (lowRankUnitaryConj T).toAlgEquiv.toAlgHom.map_smul_of_tower _ _
    rw [chartDirection_smul_real,hM,← lowRank_chartDirection_unitaryCoord,
      ← chartDirection_smul_real] at h
    have he := congrArg pauliCoordinates h
    simpa only [RingHom.id_apply,lowRank_pauliCoordinates_chartDirection] using he

noncomputable def lowRankBell_unitaryCoordCLM (T : unitary Operator) : Coord →L[ℝ] Coord :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Coord) (F' := Coord) (lowRankBell_unitaryCoordLM T)

/-- The local inverse-time Bell optimizer branches transport to the whole
local-unitary Bell orbit. -/
theorem lowRankBell_transport_inverse_time_branches (U V : LowRankQubitUnitary)
    (h : ∀ y0 : Coord, ∃ Q : ℝ × Coord → Coord, ContDiffAt ℝ 1 Q (0,y0) ∧
      ∀ᶠ p : ℝ × Coord in 𝓝 (0,y0), 0 < p.1 →
        inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) p.2 (p.1⁻¹) = Q p)
    (y0 : Coord) :
    let T := lowRankLocalTensorUnitary U V
    ∃ Q : ℝ × Coord → Coord, ContDiffAt ℝ 1 Q (0,y0) ∧
      ∀ᶠ p : ℝ × Coord in 𝓝 (0,y0), 0 < p.1 →
        inverseTiltedPath (lowRank_unitaryConj_psd T (lowRankSchmidtPure_psd (1/2) (1/2)))
          p.2 (p.1⁻¹) = Q p := by
  let T := lowRankLocalTensorUnitary U V
  let I := lowRankBell_unitaryCoordCLM (star T)
  let O := lowRankBell_unitaryCoordCLM T
  let P := fun p : ℝ × Coord => (p.1,I p.2)
  let hρ : lowRankBellInput.PosSemidef := lowRankSchmidtPure_psd (1/2) (1/2)
  obtain ⟨Q,hQ,hbr⟩ := h (I y0)
  have hP : ContDiffAt ℝ 1 P (0,y0) := contDiffAt_fst.prodMk
    (I.contDiff.contDiffAt.comp _ contDiffAt_snd)
  have hP0 : P (0,y0) = (0,I y0) := rfl
  have hQ' : ContDiffAt ℝ 1 Q (P (0,y0)) := hP0.symm ▸ hQ
  have hO : ContDiff ℝ 1 (O : Coord → Coord) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Coord) (F := Coord) (n := 1) O
  have hQc : ContDiffAt ℝ 1 (O ∘ Q ∘ P) (0,y0) :=
    hO.contDiffAt.comp (0,y0) (hQ'.comp (0,y0) hP)
  refine ⟨O ∘ Q ∘ P,hQc,?_⟩
  have ht : Tendsto P (𝓝 (0,y0)) (𝓝 (0,I y0)) := hP.continuousAt.tendsto
  filter_upwards [ht hbr] with p hp hs
  have ha := lowRank_local_inverseTiltedPath_conj U V hρ (I p.2) (inv_nonneg.mpr hs.le)
  have hi : lowRankUnitaryCoord T (I p.2) = p.2 := by
    change lowRankUnitaryCoord T (lowRankUnitaryCoord (star T) p.2) = p.2
    simpa only [star_star] using lowRank_unitaryCoord_inverse (star T) p.2
  change inverseTiltedPath (lowRank_unitaryConj_psd T hρ) (lowRankUnitaryCoord T (I p.2)) p.1⁻¹ =
    O (inverseTiltedPath hρ (I p.2) p.1⁻¹) at ha
  rw [hi] at ha
  exact ha.trans (congrArg O (hp hs))

theorem lowRankBell_local_l1_of_inverse_time_branches (U V : LowRankQubitUnitary)
    (h : ∀ y0 : Coord, ∃ Q : ℝ × Coord → Coord, ContDiffAt ℝ 1 Q (0,y0) ∧
      ∀ᶠ p : ℝ × Coord in 𝓝 (0,y0), 0 < p.1 →
        inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) p.2 (p.1⁻¹) = Q p)
    (i : Fin 15) :
    let hρ := lowRank_unitaryConj_psd (lowRankLocalTensorUnitary U V)
      (lowRankSchmidtPure_psd (1/2) (1/2))
    IntegrableOn (fun z : ℝ × Coord => deriv (inverseTiltedPath hρ z.2) z.1 i)
      (Ioi 0 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  let T := lowRankLocalTensorUnitary U V
  let hρ : (lowRankUnitaryConj T lowRankBellInput).PosSemidef :=
    lowRank_unitaryConj_psd T (lowRankSchmidtPure_psd (1/2) (1/2))
  obtain ⟨C,Z,hC,hZ,hd⟩ := lowRank_uniform_inverse_sq_of_branches hρ
    (fun y _ => lowRankBell_transport_inverse_time_branches U V h y)
  exact lowRank_l1_of_uniform_inverse_sq_speed hρ hC hZ hd i

theorem lowRankBell_local_reconstruction_of_inverse_time_branches (U V : LowRankQubitUnitary)
    (h : ∀ y0 : Coord, ∃ Q : ℝ × Coord → Coord, ContDiffAt ℝ 1 Q (0,y0) ∧
      ∀ᶠ p : ℝ × Coord in 𝓝 (0,y0), 0 < p.1 →
        inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) p.2 (p.1⁻¹) = Q p) :
    let ρ := lowRankUnitaryConj (lowRankLocalTensorUnitary U V) lowRankBellInput
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy ρ) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) /
        ((volume : Measure Coord) initialTiltBall).toReal = pauliCoordinates A i := by
  let T := lowRankLocalTensorUnitary U V
  let hρ : (lowRankUnitaryConj T lowRankBellInput).PosSemidef :=
    lowRank_unitaryConj_psd T (lowRankSchmidtPure_psd (1/2) (1/2))
  obtain ⟨C,Z,hC,hZ,hd⟩ := lowRank_uniform_inverse_sq_of_branches hρ
    (fun y _ => lowRankBell_transport_inverse_time_branches U V h y)
  obtain ⟨q,hq,hm,H⟩ := manuscriptWeight_reconstructs_of_integrable hρ
    (lowRank_l1_of_uniform_inverse_sq_speed hρ hC hZ hd)
  obtain ⟨hs,hm'⟩ := operatorCrossEntropy_separable_min_of_chart hq hm
  refine ⟨affineState pauliBasis q,hs,hm',?_⟩
  intro i
  rw [pauliCoordinates_affinePauli, H i]
  have hn : ((volume : Measure Coord) initialTiltBall).toReal ≠ 0 :=
    (ENNReal.toReal_pos initialTiltBall_volume_pos.ne'
      (initialTiltBall_compact.measure_lt_top (μ := volume)).ne).ne'
  field_simp

#print axioms lowRankBell_transport_inverse_time_branches
#print axioms lowRankBell_local_l1_of_inverse_time_branches
end Vienna08
