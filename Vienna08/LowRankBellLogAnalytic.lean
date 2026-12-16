module
public import Vienna08.LowRankBellSpectralGap
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
open Matrix Set Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator NNReal ENNReal
namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 850000

noncomputable def lowRankPdLogSeries (E : Type*) [NormedRing E] [NormedAlgebra ℝ E] :
    FormalMultilinearSeries ℝ E E :=
  FormalMultilinearSeries.ofScalars E (fun n : ℕ => -(n : ℝ)⁻¹)

theorem lowRankPdLogSeries_radius_ge_one (E : Type*) [NormedRing E] [NormedAlgebra ℝ E]
    [NormOneClass E] : 1 ≤ (lowRankPdLogSeries E).radius := by
  apply (lowRankPdLogSeries E).le_radius_of_bound 1 (r := 1)
  intro n
  rw [NNReal.coe_one, one_pow, mul_one]
  unfold lowRankPdLogSeries
  rw [FormalMultilinearSeries.ofScalars_norm]
  by_cases hn : n = 0
  · subst n; norm_num
  · have h : 0 < n := Nat.pos_of_ne_zero hn
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    exact (inv_le_one₀ (Nat.cast_pos.mpr h)).mpr (by exact_mod_cast h)

noncomputable def lowRankPdPowerLog {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    (x : E) : E := (lowRankPdLogSeries E).sum (1-x)

theorem lowRankPdPowerLog_analyticAt {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [NormOneClass E] [CompleteSpace E] {x : E} (h : ‖1-x‖ < 1) :
    AnalyticAt ℝ lowRankPdPowerLog x := by
  let p := lowRankPdLogSeries E
  have hr : 1 ≤ p.radius := lowRankPdLogSeries_radius_ge_one E
  have hx : 1-x ∈ Metric.eball 0 p.radius := by
    change edist (1-x) 0 < p.radius
    apply lt_of_lt_of_le _ hr
    have hs : edist (1-x) 0 < ENNReal.ofReal 1 := by rwa [edist_lt_ofReal,dist_zero_right]
    simpa using hs
  have ha := p.analyticOnNhd (1-x) hx
  have h₁ : AnalyticAt ℝ (fun z : E => 1-z) x := by fun_prop
  exact ha.comp h₁

theorem lowRankPdPowerLog_eq_real {x : ℝ} (h : |1-x| < 1) :
    lowRankPdPowerLog x = Real.log x := by
  let r := 1-x
  have hr := Real.hasSum_pow_div_log_of_abs_lt_one (x := r) h
  have hs := hr.neg
  have hs' : HasSum (fun n : ℕ => -(r^(n+1))/((n:ℝ)+1)) (Real.log x) := by
    simpa only [Nat.cast_add,Nat.cast_one,neg_div,neg_neg,r,sub_sub_cancel] using hs
  let P := lowRankPdLogSeries ℝ
  have hR : 1 ≤ P.radius := lowRankPdLogSeries_radius_ge_one ℝ
  have hsmall : edist r 0 < ENNReal.ofReal 1 := by
    rw [edist_lt_ofReal,dist_zero_right, Real.norm_eq_abs]
    exact h
  have hmem : r ∈ Metric.eball 0 P.radius :=
    (show edist r 0 < 1 by simpa using hsmall).trans_le hR
  have hsum := P.summable hmem
  have he : P.sum r = ∑' n : ℕ, -(n:ℝ)⁻¹ * r^n := by
    change FormalMultilinearSeries.ofScalarsSum (fun n : ℕ => -(n:ℝ)⁻¹) r = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    rfl
  change P.sum r = _
  rw [he]
  have hsum' : Summable (fun n : ℕ => -(n:ℝ)⁻¹ * r^n) := by
    simpa [P,lowRankPdLogSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using hsum
  rw [hsum'.tsum_eq_zero_add]
  simp only [Nat.cast_zero,_root_.inv_zero,neg_zero,zero_mul,zero_add,Nat.cast_succ]
  calc
    _ = ∑' n : ℕ, -r^(n+1)/((n:ℝ)+1) := tsum_congr (fun n => by rw [div_eq_mul_inv]; ring)
    _ = _ := hs'.tsum_eq

theorem lowRank_pd_density_sub_one_opNorm_lt {A : Operator}
    (hA : A.PosDef) (htr : A.trace=1) : ‖1-A‖ < 1 := by
  let s := hA.isHermitian.eigenvalues
  let U := hA.isHermitian.eigenvectorUnitary
  let D : Operator := diagonal fun i => (s i : ℂ)
  let F := Unitary.conjStarAlgAut ℂ Operator U
  have hFD : F D = A := hA.isHermitian.spectral_theorem.symm
  rw [← hFD, ← map_one F, ← map_sub F, Unitary.conjStarAlgAut_apply]
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [← Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_lt_iff zero_lt_one).mpr
  intro i
  change ‖(1 : ℂ)-(s i : ℂ)‖ < 1
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hle := lowRank_density_eigenvalues_le_one hA.posSemidef htr i
  have hpos := hA.eigenvalues_pos i
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

#print axioms lowRankPdPowerLog_analyticAt
#print axioms lowRankPdPowerLog_eq_real
#print axioms lowRank_pd_density_sub_one_opNorm_lt

private theorem lowRank_scalar_pdLog_hasSum {x : ℝ} (h : |1-x| < 1) :
    HasSum (fun n : ℕ => -(n:ℝ)⁻¹ * (1-x)^n) (Real.log x) := by
  let P := lowRankPdLogSeries ℝ
  have hx : 1-x ∈ Metric.eball 0 P.radius := by
    have hsmall : edist (1-x) 0 < ENNReal.ofReal 1 := by
      rw [edist_lt_ofReal,dist_zero_right,Real.norm_eq_abs]
      exact h
    exact (show edist (1-x) 0 < 1 by simpa using hsmall).trans_le
      (lowRankPdLogSeries_radius_ge_one ℝ)
  have H := P.hasSum hx
  have hval : P.sum (1-x) = Real.log x := lowRankPdPowerLog_eq_real h
  rw [hval] at H
  simpa [P,lowRankPdLogSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using H

theorem lowRank_pd_powerLog_eq_resolventLog {A : Operator} (hA : A.PosDef)
    (htr : A.trace=1) : lowRankPdPowerLog A = resolventLog A := by
  let s := hA.isHermitian.eigenvalues
  let U := hA.isHermitian.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ Operator U
  let T : (Basis → ℝ) →ₗ[ℝ] Operator := {
    toFun f := diagonal fun i => (f i : ℂ)
    map_add' f g := by
      ext i j
      by_cases hij : i=j <;> simp [Matrix.diagonal_apply,hij]
    map_smul' r f := by
      ext i j
      by_cases hij : i=j <;> simp [Matrix.diagonal_apply,hij,Complex.real_smul] }
  let J₀ := (F.toAlgEquiv.toLinearMap.restrictScalars ℝ).comp T
  let J := J₀.mkContinuous 1 (fun f => by
    change ‖F (diagonal fun i => (f i : ℂ))‖ ≤ 1 * ‖f‖
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal, one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
    intro i
    simpa only [Complex.norm_real] using norm_le_pi_norm f i)
  have hs0 (i : Basis) : |1-s i| < 1 := by
    have hle := lowRank_density_eigenvalues_le_one hA.posSemidef htr i
    have hpos := hA.eigenvalues_pos i
    change s i ≤ 1 at hle
    change 0 < s i at hpos
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  let p := lowRankPdLogSeries Operator
  have hdata : HasSum (fun n : ℕ => fun i : Basis => -(n : ℝ)⁻¹ * (1-s i)^n)
      (fun i : Basis => Real.log (s i)) := by
    unfold HasSum
    apply tendsto_pi_nhds.mpr
    intro i
    have h := lowRank_scalar_pdLog_hasSum (hs0 i)
    unfold HasSum at h
    simpa only [Finset.sum_apply] using h
  have hmap := hdata.mapL J
  have hID : F (diagonal fun i => ((1-s i : ℝ) : ℂ)) = 1-A := by
    have hdiag : diagonal (fun i => ((1-s i : ℝ) : ℂ)) =
        (1 : Operator) - diagonal (fun i => (s i : ℂ)) := by
      rw [← Matrix.diagonal_one,Matrix.diagonal_sub]
      congr 1
      funext i
      norm_num [Complex.ofReal_sub]
    have hF : F (diagonal fun i => (s i : ℂ)) = A := hA.isHermitian.spectral_theorem.symm
    rw [hdiag,map_sub,map_one,hF]
  have hterm (n : ℕ) :
      J (fun i : Basis => -(n : ℝ)⁻¹ * (1-s i)^n) = p n (fun _ => 1-A) := by
    have hh : diagonal (fun i : Basis => ((-(n:ℝ)⁻¹*(1-s i)^n : ℝ) : ℂ)) =
        (-(n:ℝ)⁻¹) • (diagonal fun i => ((1-s i : ℝ) : ℂ))^n := by
      rw [Matrix.diagonal_pow]
      ext i j
      by_cases hij : i=j <;> simp [Matrix.diagonal_apply,hij,Complex.real_smul,
        Complex.ofReal_mul,Complex.ofReal_pow]
    change F (diagonal fun i => ((-(n:ℝ)⁻¹*(1-s i)^n : ℝ) : ℂ)) = _
    rw [hh]
    have hm := F.toAlgEquiv.toAlgHom.map_smul_of_tower (-(n:ℝ)⁻¹)
      ((diagonal fun i => ((1-s i : ℝ) : ℂ))^n)
    change F ((-(n:ℝ)⁻¹) • (diagonal fun i => ((1-s i : ℝ) : ℂ))^n) =
      p n (fun _ => 1-A)
    have hm' : F ((-(n:ℝ)⁻¹) • (diagonal fun i => ((1-s i : ℝ) : ℂ))^n) =
        (-(n:ℝ)⁻¹) • F ((diagonal fun i => ((1-s i : ℝ) : ℂ))^n) := hm
    calc
      _ = (-(n:ℝ)⁻¹) • F ((diagonal fun i => ((1-s i : ℝ) : ℂ))^n) := hm'
      _ = (-(n:ℝ)⁻¹) • (1-A)^n := by rw [map_pow,hID]
      _ = _ := (FormalMultilinearSeries.ofScalars_apply_eq (fun k : ℕ => -(k:ℝ)⁻¹) (1-A) n).symm
  have hh : p.sum (1-A) = J (fun i => Real.log (s i)) := by
    rw [← hmap.tsum_eq]
    exact tsum_congr (fun n => (hterm n).symm)
  rw [resolventLog_eq_cfc hA]
  exact hh

private noncomputable def lowRank_analyticChartDirection : Coord →L[ℝ] Operator :=
  (show Coord →ₗ[ℝ] Operator from
    { toFun := chartDirection pauliBasis
      map_add' := chartDirection_add_real
      map_smul' := chartDirection_smul_real }).toContinuousLinearMap

private noncomputable def lowRank_analyticTraceLogReadout (ρ : Operator) : Operator →L[ℝ] ℝ :=
  (show Operator →ₗ[ℝ] ℝ from
    { toFun := fun A => (ρ*A).trace.re
      map_add' := fun A B => by simp [mul_add,Matrix.trace_add]
      map_smul' := fun r A => by
        simp [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,smul_eq_mul] }).toContinuousLinearMap

theorem lowRank_entropyObjective_analyticAt_positive (ρ : Operator) {q : Coord}
    (hq : positiveDefinite (affineState pauliBasis q)) :
    AnalyticAt ℝ (entropyObjective ρ) q := by
  let F : Coord → Operator := affineState pauliBasis
  have hf : F = fun p => affineState pauliBasis 0 + lowRank_analyticChartDirection p := by
    funext p
    have h := affineState_add_direction pauliBasis 0 p 1
    change affineState pauliBasis p = affineState pauliBasis 0 + chartDirection pauliBasis p
    simpa only [one_smul,zero_add] using h
  have hf' : AnalyticAt ℝ F q := by
    rw [hf]
    exact analyticAt_const.add (lowRank_analyticChartDirection.analyticAt q)
  have hA := positiveDefinite_iff_matrix.mp hq
  have hn := lowRank_pd_density_sub_one_opNorm_lt hA (affinePauli_trace q)
  have H := (lowRank_analyticTraceLogReadout ρ).analyticAt (lowRankPdPowerLog (F q))
  have hl : AnalyticAt ℝ (lowRankPdPowerLog ∘ F) q := (lowRankPdPowerLog_analyticAt hn).comp hf'
  have ha : AnalyticAt ℝ (fun p => -lowRank_analyticTraceLogReadout ρ (lowRankPdPowerLog (F p))) q :=
    (H.comp (f := lowRankPdPowerLog ∘ F) hl).neg
  apply ha.congr
  have hOpen := positivePauliDomain_open.mem_nhds hq
  filter_upwards [hOpen] with p hp
  change -((ρ * lowRankPdPowerLog (affineState pauliBasis p)).trace.re) =
    entropyObjective ρ p
  rw [lowRank_pd_powerLog_eq_resolventLog (positiveDefinite_iff_matrix.mp hp) (affinePauli_trace p)]
  rfl

#print axioms lowRank_pd_powerLog_eq_resolventLog
#print axioms lowRank_entropyObjective_analyticAt_positive
end Vienna08
