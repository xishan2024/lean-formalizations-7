module
public import Vienna08.LowRankLocalUnitaryPath
public import Vienna08.LowRankSchmidtTail

@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped ComplexOrder Topology
namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

private theorem lowRank_hessian_trace_split (ρ : Operator) (t : ℝ)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) (v : Coord) :
    let A := affineState pauliBasis q
    let W := chartDirection pauliBasis v
    dot (tiltedHessianCLM ρ t q v) v =
      traceLogCurvature 1 A W +
        traceLogCurvature 1 (partialTranspose A) (partialTranspose W) +
        t * traceLogCurvature ρ A W := by
  let A := affineState pauliBasis q
  let W := chartDirection pauliBasis v
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hP : (partialTranspose A).PosDef := positiveDefinite_iff_matrix.mp hq.2
  rw [coe_tiltedHessianCLM ρ t hq, ← tiltedSecondDirectional_eq_dot_hessian ρ t hq]
  change -(dLogMixedMatrix A W W).trace.re -
    (dLogMixedMatrix (partialTranspose A) (partialTranspose W) (partialTranspose W)).trace.re -
    t * (ρ * dLogMixedMatrix A W W).trace.re = _
  rw [dLogMixedMatrix_diag, dLogMixedMatrix_diag]
  have h₁ := trace_dLogCurvature_eq_neg hA (1 : Operator) W
  have h₂ := trace_dLogCurvature_eq_neg hP (1 : Operator) (partialTranspose W)
  rw [one_mul] at h₁ h₂
  rw [h₁, h₂, trace_dLogCurvature_eq_neg hA]
  ring

theorem lowRank_local_tiltedHessian_conj (U V : LowRankQubitUnitary) (ρ : Operator)
    (t : ℝ) {q : Coord} (hq : q ∈ strictDomain pauliBasis) (v : Coord) :
    let T := lowRankLocalTensorUnitary U V
    dot (tiltedHessianCLM (lowRankUnitaryConj T ρ) t (lowRankUnitaryCoord T q)
      (lowRankUnitaryCoord T v)) (lowRankUnitaryCoord T v) =
      dot (tiltedHessianCLM ρ t q v) v := by
  let T := lowRankLocalTensorUnitary U V
  let T' := lowRankLocalTensorUnitary U (Matrix.UnitaryGroup.map_star V)
  let A := affineState pauliBasis q
  let W := chartDirection pauliBasis v
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hP : (partialTranspose A).PosDef := positiveDefinite_iff_matrix.mp hq.2
  have hs := lowRank_hessian_trace_split ρ t hq v
  have ht := lowRank_hessian_trace_split (lowRankUnitaryConj T ρ) t
    (lowRank_local_unitaryCoord_strict U V hq) (lowRankUnitaryCoord T v)
  change dot (tiltedHessianCLM (lowRankUnitaryConj T ρ) t (lowRankUnitaryCoord T q)
      (lowRankUnitaryCoord T v)) (lowRankUnitaryCoord T v) = _
  rw [ht,hs,lowRank_affine_unitaryCoord,lowRank_chartDirection_unitaryCoord]
  have hPA : partialTranspose (lowRankUnitaryConj T A) = lowRankUnitaryConj T' (partialTranspose A) :=
    lowRank_local_conj_partialTranspose U V A
  have hPW : partialTranspose (lowRankUnitaryConj T W) = lowRankUnitaryConj T' (partialTranspose W) :=
    lowRank_local_conj_partialTranspose U V W
  change traceLogCurvature 1 (lowRankUnitaryConj T A) (lowRankUnitaryConj T W) +
    traceLogCurvature 1 (partialTranspose (lowRankUnitaryConj T A)) (partialTranspose (lowRankUnitaryConj T W)) +
    t * traceLogCurvature (lowRankUnitaryConj T ρ) (lowRankUnitaryConj T A) (lowRankUnitaryConj T W) = _
  rw [hPA,hPW,lowRank_unitary_traceLogCurvature T ρ hA W]
  have h₁ : traceLogCurvature 1 (lowRankUnitaryConj T A) (lowRankUnitaryConj T W) =
      traceLogCurvature 1 A W := by
    simpa only [lowRankUnitaryConj,map_one] using lowRank_unitary_traceLogCurvature T 1 hA W
  have h₂ : traceLogCurvature 1 (lowRankUnitaryConj T' (partialTranspose A))
      (lowRankUnitaryConj T' (partialTranspose W)) =
      traceLogCurvature 1 (partialTranspose A) (partialTranspose W) := by
    simpa only [lowRankUnitaryConj,map_one] using
      lowRank_unitary_traceLogCurvature T' 1 hP (partialTranspose W)
  rw [h₁,h₂]

theorem lowRank_unitaryCoord_norm_sq_le (T : unitary Operator) (v : Coord) :
    ‖lowRankUnitaryCoord T v‖^2 ≤ 15 * ‖v‖^2 := by
  let w := lowRankUnitaryCoord T v
  have h₀ : 0 ≤ dot w w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hpart (i : Fin 15) : w i * w i ≤ dot w w :=
    Finset.single_le_sum (f := fun k => w k * w k) (fun k _ => mul_self_nonneg (w k)) (Finset.mem_univ i)
  have hn : ‖w‖ ≤ Real.sqrt (dot w w) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) h₀, sq_abs, pow_two]
    exact hpart i
  have h₁ : ‖w‖^2 ≤ dot w w := by
    have h := mul_le_mul hn hn (norm_nonneg _) (Real.sqrt_nonneg _)
    simpa only [← pow_two,Real.sq_sqrt h₀] using h
  have hh := abs_dot_le_norm_coord v v
  rw [show dot w w = dot v v from lowRank_dot_unitaryCoord T v v]
    at h₀ h₁
  rw [abs_of_nonneg h₀] at hh
  exact h₁.trans (by simpa only [pow_two,mul_assoc] using hh)

theorem lowRank_localUnitary_coercivity_transfer (U V : LowRankQubitUnitary) {ρ : Operator}
    (hρ : ρ.PosSemidef) {μ : ℝ} (hμ : 0 < μ)
    (H : ∀ y ∈ initialTiltBall, ∀ t ≥ (1 : ℝ), ∀ v : Coord,
      μ * t * ‖v‖^2 ≤ dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t) v) v) :
    let T := lowRankLocalTensorUnitary U V
    let ρ' := lowRankUnitaryConj T ρ
    let hρ' := lowRank_unitaryConj_psd T hρ
    ∀ y ∈ initialTiltBall, ∀ t ≥ (1 : ℝ), ∀ v : Coord,
      (μ/15) * t * ‖v‖^2 ≤ dot (tiltedHessianCLM ρ' t (inverseTiltedPath hρ' y t) v) v := by
  let T := lowRankLocalTensorUnitary U V
  let hρ' := lowRank_unitaryConj_psd T hρ
  change ∀ y ∈ initialTiltBall, ∀ t ≥ (1 : ℝ), ∀ v : Coord,
      (μ/15) * t * ‖v‖^2 ≤
        dot (tiltedHessianCLM (lowRankUnitaryConj T ρ) t (inverseTiltedPath hρ' y t) v) v
  intro y hy t ht v
  let z := lowRankUnitaryCoord (star T) y
  let w := lowRankUnitaryCoord (star T) v
  have hz : z ∈ initialTiltBall := by
    change dot z z ≤ 1
    rw [show dot z z = dot y y from lowRank_dot_unitaryCoord (star T) y y]
    exact hy
  have hy' : lowRankUnitaryCoord T z = y := by
    simpa only [z,star_star] using lowRank_unitaryCoord_inverse (star T) y
  have hv' : lowRankUnitaryCoord T w = v := by
    simpa only [w,star_star] using lowRank_unitaryCoord_inverse (star T) v
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hpath := lowRank_local_inverseTiltedPath_conj U V hρ z ht0
  change inverseTiltedPath hρ' (lowRankUnitaryCoord T z) t =
    lowRankUnitaryCoord T (inverseTiltedPath hρ z t) at hpath
  rw [hy'] at hpath
  have hh := lowRank_local_tiltedHessian_conj U V ρ t (inverseTiltedPath_min hρ z t ht0).1 w
  change dot (tiltedHessianCLM (lowRankUnitaryConj T ρ) t
    (lowRankUnitaryCoord T (inverseTiltedPath hρ z t)) (lowRankUnitaryCoord T w))
      (lowRankUnitaryCoord T w) = _ at hh
  rw [← hpath,hv'] at hh
  have h₁ := lowRank_unitaryCoord_norm_sq_le T w
  rw [hv'] at h₁
  change _ ≤ dot (tiltedHessianCLM (lowRankUnitaryConj T ρ) t (inverseTiltedPath hρ' y t) v) v
  rw [hh]
  have hc : 0 ≤ (μ/15)*t := mul_nonneg (div_nonneg hμ.le (by norm_num)) ht0
  exact ((mul_le_mul_of_nonneg_left h₁ hc).trans_eq (by ring)).trans (H z hz t ht w)

#print axioms lowRank_localUnitary_coercivity_transfer
end Vienna08
