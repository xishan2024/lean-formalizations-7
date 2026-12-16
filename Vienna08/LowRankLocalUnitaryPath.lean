module
public import Vienna08.LowRankLocalUnitary
public import Vienna08.TiltedFullRankTail

@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped ComplexOrder MatrixOrder Kronecker Topology
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

theorem lowRank_localTensor_star (U V : LowRankQubitUnitary) :
    lowRankLocalTensorUnitary (star U) (star V) = star (lowRankLocalTensorUnitary U V) := by
  apply Subtype.ext
  simp only [lowRankLocalTensorUnitary,Unitary.coe_star,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker]

theorem lowRank_unitaryConj_psd (U : unitary Operator) {ρ : Operator} (hρ : ρ.PosSemidef) :
    (lowRankUnitaryConj U ρ).PosSemidef := by
  unfold lowRankUnitaryConj
  rw [Unitary.conjStarAlgAut_apply]
  exact (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff.mpr hρ

theorem lowRank_local_unitaryCoord_strict (U V : LowRankQubitUnitary) {q : Coord}
    (hq : q ∈ strictDomain pauliBasis) :
    lowRankUnitaryCoord (lowRankLocalTensorUnitary U V) q ∈ strictDomain pauliBasis := by
  let T := lowRankLocalTensorUnitary U V
  change positiveDefinite (affineState pauliBasis (lowRankUnitaryCoord T q)) ∧
    positiveDefinite (partialTranspose (affineState pauliBasis (lowRankUnitaryCoord T q)))
  rw [lowRank_affine_unitaryCoord]
  constructor
  · exact positiveDefinite_iff_matrix.mpr
      (posDef_unitary_conj T (positiveDefinite_iff_matrix.mp hq.1))
  · change positiveDefinite (partialTranspose (lowRankUnitaryConj (lowRankLocalTensorUnitary U V) _))
    rw [lowRank_local_conj_partialTranspose]
    exact positiveDefinite_iff_matrix.mpr (posDef_unitary_conj _
      (positiveDefinite_iff_matrix.mp hq.2))

theorem lowRank_local_tiltedObjective_conj (U V : LowRankQubitUnitary)
    (ρ : Operator) (t : ℝ) (y q : Coord) (hq : q ∈ strictDomain pauliBasis) :
    let T := lowRankLocalTensorUnitary U V
    tiltedObjective (lowRankUnitaryConj T ρ) t (lowRankUnitaryCoord T y) (lowRankUnitaryCoord T q) =
      tiltedObjective ρ t y q := by
  let T := lowRankLocalTensorUnitary U V
  let T' := lowRankLocalTensorUnitary U (Matrix.UnitaryGroup.map_star V)
  let A := affineState pauliBasis q
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hA' : (lowRankUnitaryConj T A).PosDef := posDef_unitary_conj T hA
  have hp : partialTranspose (lowRankUnitaryConj T A) = lowRankUnitaryConj T' (partialTranspose A) :=
    lowRank_local_conj_partialTranspose U V A
  change tiltedObjective (lowRankUnitaryConj T ρ) t (lowRankUnitaryCoord T y) (lowRankUnitaryCoord T q) = _
  unfold tiltedObjective entropyObjective logDet
  rw [lowRank_affine_unitaryCoord,lowRank_det_conj, hp, lowRank_det_conj, lowRank_dot_unitaryCoord]
  exact congrArg (fun z : ℝ =>
    -Real.log A.det.re - Real.log (partialTranspose A).det.re + t * -z - dot y q)
    (traceLog_unitary_conj_both T ρ hA hA')

theorem lowRank_local_inverseTiltedPath_conj (U V : LowRankQubitUnitary) {ρ : Operator}
    (hρ : ρ.PosSemidef) (y : Coord) {t : ℝ} (ht : 0 ≤ t) :
    let T := lowRankLocalTensorUnitary U V
    inverseTiltedPath (lowRank_unitaryConj_psd T hρ) (lowRankUnitaryCoord T y) t =
      lowRankUnitaryCoord T (inverseTiltedPath hρ y t) := by
  let T := lowRankLocalTensorUnitary U V
  let hρ' := lowRank_unitaryConj_psd T hρ
  let q := inverseTiltedPath hρ y t
  let y' := lowRankUnitaryCoord T y
  have hq := (inverseTiltedPath_min hρ y t ht).1
  have hmin : IsMinOn (tiltedObjective (lowRankUnitaryConj T ρ) t y') (strictDomain pauliBasis)
      (lowRankUnitaryCoord T q) := by
    intro p hp
    let r := lowRankUnitaryCoord (star T) p
    have hr : r ∈ strictDomain pauliBasis := by
      dsimp [r]
      rw [← lowRank_localTensor_star]
      exact lowRank_local_unitaryCoord_strict (star U) (star V) hp
    have he : lowRankUnitaryCoord T r = p := by
      dsimp [r]
      simpa only [star_star] using lowRank_unitaryCoord_inverse (star T) p
    have hh := (inverseTiltedPath_min hρ y t ht).2 hr
    have e₁ := lowRank_local_tiltedObjective_conj U V ρ t y q hq
    have e₂ := lowRank_local_tiltedObjective_conj U V ρ t y r hr
    change tiltedObjective ρ t y q ≤ tiltedObjective ρ t y r at hh
    change tiltedObjective (lowRankUnitaryConj T ρ) t y' (lowRankUnitaryCoord T q) =
      tiltedObjective ρ t y q at e₁
    change tiltedObjective (lowRankUnitaryConj T ρ) t y' (lowRankUnitaryCoord T r) =
      tiltedObjective ρ t y r at e₂
    rw [he] at e₂
    exact e₁.le.trans (hh.trans e₂.ge)
  obtain ⟨w, _, hu⟩ := exists_unique_tiltedObjective_minimizer hρ' ht y'
  exact (hu _ (inverseTiltedPath_min hρ' y' t ht)).trans
    (hu _ ⟨lowRank_local_unitaryCoord_strict U V hq,hmin⟩).symm

theorem lowRank_unitary_traceLogCurvature (U : unitary Operator) (ρ : Operator)
    {A : Operator} (hA : A.PosDef) (W : Operator) :
    traceLogCurvature (lowRankUnitaryConj U ρ) (lowRankUnitaryConj U A) (lowRankUnitaryConj U W) =
      traceLogCurvature ρ A W := by
  let F := lowRankUnitaryConj U
  unfold traceLogCurvature lowRankUnitaryConj
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' := (uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one)) ▸ hu
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (logSegment_isUnit hA hu')
  have hinv : (F (logSegment A u))⁻¹ = F ((logSegment A u)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul,Matrix.mul_nonsing_inv _ hd,map_one]
  let R := (logSegment A u)⁻¹
  change (2*u) * (F ρ * ((logSegment (F A) u)⁻¹ * F W * (logSegment (F A) u)⁻¹ *
    F W * (logSegment (F A) u)⁻¹)).trace.re = (2*u)*(ρ*(R*W*R*W*R)).trace.re
  have hs : logSegment (F A) u = F (logSegment A u) := logSegment_conj U A u
  rw [hs, hinv, ← map_mul F, ← map_mul F, ← map_mul F, ← map_mul F, ← map_mul F]
  exact congrArg (fun z : ℂ => (2*u)*z.re) (trace_unitary_conj U _)

#print axioms lowRank_local_inverseTiltedPath_conj
#print axioms lowRank_unitary_traceLogCurvature
end Vienna08
