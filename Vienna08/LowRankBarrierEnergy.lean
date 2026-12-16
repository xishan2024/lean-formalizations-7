module
public import Vienna08.TiltedFullRankTail
@[expose] public section
open Set Filter MeasureTheory Matrix
open scoped ComplexOrder Topology
namespace Vienna08
theorem tiltedHessian_barrier_uniform_coercive {ρ : Operator} (hρ : ρ.PosSemidef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ t : ℝ, 0 ≤ t → ∀ q ∈ strictDomain pauliBasis, ∀ v : Coord,
      μ * ‖v‖^2 ≤ dot (tiltedHessianCLM ρ t q v) v := by
  have hrank : 3 ≤ (1 : Operator).rank := by
    rw [Matrix.rank_one]
    decide
  obtain ⟨μ,hμ,H⟩ :=
    traceLogCurvature_uniform_coercive (ρ := (1 : Operator)) Matrix.PosSemidef.one hrank
  refine ⟨μ,hμ,?_⟩
  intro t ht q hq v
  rw [coe_tiltedHessianCLM ρ t hq, ← tiltedSecondDirectional_eq_dot_hessian ρ t hq]
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq.1
  have hT : (partialTranspose A).PosDef := positiveDefinite_iff_matrix.mp hq.2
  have hV : V.IsHermitian := chartDirection_isHermitian v
  have hTV : (partialTranspose V).IsHermitian :=
    hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian (hermitian_iff_matrix.mpr hV))
  have hbar₁ := traceLogCurvature_nonneg Matrix.PosSemidef.one hA hV
  have hbar₂ := traceLogCurvature_nonneg Matrix.PosSemidef.one hT hTV
  have hcurv := mul_nonneg ht (traceLogCurvature_nonneg hρ hA hV)
  have hbound := H q hq v
  change _ ≤ -(dLogMixedMatrix A V V).trace.re -
    (dLogMixedMatrix (partialTranspose A) (partialTranspose V) (partialTranspose V)).trace.re -
    t * (ρ * dLogMixedMatrix A V V).trace.re
  rw [dLogMixedMatrix_diag, dLogMixedMatrix_diag]
  have h₁ := trace_dLogCurvature_eq_neg hA (1 : Operator) V
  have h₂ := trace_dLogCurvature_eq_neg hT (1 : Operator) (partialTranspose V)
  rw [one_mul] at h₁ h₂
  rw [h₁, h₂, trace_dLogCurvature_eq_neg hA]
  exact le_trans hbound (by linarith only [hbar₂,hcurv])


theorem inverseTiltedPath_squared_speed_tail {ρ : Operator} (hρ : ρ.PosSemidef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ y ∈ initialTiltBall, ∀ T : ℝ, 1 ≤ T →
      IntegrableOn (fun t => ‖deriv (inverseTiltedPath hρ y) t‖ ^ 2) (Ioi T) ∧
      (∫ t in Ioi T, ‖deriv (inverseTiltedPath hρ y) t‖ ^ 2) ≤ 248/(μ*T) := by
  obtain ⟨q,hq,L,hL,hm⟩ := exists_finite_ppt_entropy_minimum hρ
  obtain ⟨μ,hμ,Hμ⟩ := tiltedHessian_barrier_uniform_coercive hρ
  refine ⟨μ,hμ,?_⟩
  intro y hy T hT
  let f := fun t => entropyObjective ρ (inverseTiltedPath hρ y t)
  let g := fun t => f t - L
  let d := deriv f
  let V := fun t => ‖deriv (inverseTiltedPath hρ y) t‖ ^ 2
  have ht0 (t : ℝ) (ht : T ≤ t) : 0 < t := zero_lt_one.trans_le (hT.trans ht)
  have hg (t : ℝ) (ht : t ∈ Ici T) : HasDerivAt g (d t) t :=
    ((hasDerivAt_inverseTiltedEntropy hρ y (ht0 t ht)).differentiableAt.hasDerivAt).sub_const L
  have hgap (t : ℝ) (ht : T ≤ t) : 0 ≤ g t ∧ g t ≤ 248/t :=
    ⟨inverseTiltedPath_gap_nonneg hρ hL hm (ht0 t ht).le y,
      inverseTiltedPath_gap_uniform hρ hq hL (ht0 t ht) hy⟩
  have henergy (t : ℝ) (ht : T ≤ t) : μ * V t ≤ -d t := by
    rw [show -d t = dot (tiltedHessianCLM ρ t (inverseTiltedPath hρ y t)
          (deriv (inverseTiltedPath hρ y) t))
          (deriv (inverseTiltedPath hρ y) t) from
      neg_deriv_inverseTiltedEntropy_eq_energy hρ y (ht0 t ht)]
    exact Hμ t (ht0 t ht).le _ (inverseTiltedPath_min hρ y t (ht0 t ht).le).1 _
  have hdn (t : ℝ) (ht : t ∈ Ioi T) : d t ≤ 0 := by
    have h := henergy t ht.le
    have hp : 0 ≤ μ * V t := mul_nonneg hμ.le (sq_nonneg _)
    linarith
  have hlim : Tendsto g atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa [div_eq_mul_inv] using
      tendsto_inv_atTop_zero.const_mul (248 : ℝ))
    · exact (eventually_ge_atTop T).mono fun t ht => (hgap t ht).1
    · exact (eventually_ge_atTop T).mono fun t ht => (hgap t ht).2
  have hdI : IntegrableOn d (Ioi T) :=
    integrableOn_Ioi_deriv_of_nonpos' hg hdn hlim
  have hdVal : ∫ t in Ioi T, d t = 0 - g T :=
    integral_Ioi_of_hasDerivAt_of_nonpos' hg hdn hlim
  have hVM : AEStronglyMeasurable V ((volume : Measure ℝ).restrict (Ioi T)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro t ht
    have hc : ContinuousAt (fun t => deriv (inverseTiltedPath hρ y) t) t := by
      apply continuousAt_pi.mpr
      intro i
      exact (continuousAt_inverseTiltedVelocity_coord hρ (ht0 t ht.le) y i).comp (f := fun t : ℝ => (t,y))
        (continuous_id.prodMk continuous_const).continuousAt
    exact (hc.norm.pow 2).continuousWithinAt
  have hbound (t : ℝ) (ht : t ∈ Ioi T) : V t ≤ -d t / μ := by
    apply (le_div_iff₀ hμ).mpr
    simpa only [mul_comm] using henergy t ht.le
  have hVI : IntegrableOn V (Ioi T) := (hdI.neg.div_const μ).mono' hVM
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound t ht)
  refine ⟨hVI,?_⟩
  have hle := setIntegral_mono_on hVI (hdI.neg.div_const μ) measurableSet_Ioi hbound
  rw [integral_div, integral_neg', hdVal, zero_sub, neg_neg] at hle
  exact hle.trans (by
    rw [mul_comm μ T, ← div_div]
    exact div_le_div_of_nonneg_right (hgap T le_rfl).2 hμ.le)

end Vienna08
