module
public import Vienna08.LowRankBellDeterminant

@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped ComplexOrder MatrixOrder Topology
namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 950000
noncomputable local instance lowRankBellComparatorScopedInstance1 : NormedAddCommGroup Operator := Matrix.normedAddCommGroup
noncomputable local instance lowRankBellComparatorScopedInstance2 : NormedSpace ℂ Operator := Matrix.normedSpace
noncomputable local instance lowRankBellComparatorScopedInstance3 : NormedSpace ℝ Operator := Matrix.normedSpace
noncomputable local instance lowRankBellComparatorScopedInstance4 : ENormedAddMonoid Operator :=
  inferInstanceAs (ENormedAddMonoid (Basis → Basis → ℂ))

private noncomputable def lowRank_traceLeftCLM (P : Operator) : Operator →L[ℝ] ℂ :=
  ∑ i : Basis, ∑ j : Basis, (P i j) • operatorEntry j i

private theorem lowRank_traceLeftCLM_apply (P B : Operator) :
    lowRank_traceLeftCLM P B = (P*B).trace := by
  unfold lowRank_traceLeftCLM Matrix.trace Matrix.diag
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,operatorEntry_apply,
    Matrix.mul_apply, smul_eq_mul]

theorem lowRank_traceLog_on_projector_eigenvalue {P A : Operator}
    (htr : P.trace=1) (hA : A.PosDef) {kappa : ℝ} (hkappa : 0 < kappa)
    (hP : P*A = (kappa : ℂ) • P) :
    traceLog P A = Real.log kappa := by
  let L := lowRank_traceLeftCLM P
  have hL (B : Operator) : L B = (P*B).trace := lowRank_traceLeftCLM_apply P B
  have hInt := logIntegrand_intervalIntegrable hA
  unfold traceLog
  have he : (∫ u in (0:ℝ)..1, L (logIntegrand A u)) =
      L (∫ u in (0:ℝ)..1, logIntegrand A u) := L.intervalIntegral_comp_comm hInt
  rw [← hL, resolventLog_integral hA, ← he]
  have H : (∫ u in (0:ℝ)..1, L (logIntegrand A u)) =
      ∫ u in (0:ℝ)..1, (((kappa-1)/(1-u+u*kappa) : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' := (uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one)) ▸ hu
    let d := 1-u+u*kappa
    let M := logSegment A u
    have hd : 0 < d := scalarLogSegment_pos hkappa hu'
    have hM : M*M⁻¹=1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (logSegment_isUnit hA hu'))
    have hPM : P*M = (d : ℂ) • P := by
      dsimp only [M,logSegment,d]
      simp only [Matrix.mul_add, Matrix.mul_smul, mul_one, hP]
      change (((1-u : ℝ) : ℂ) • P + (u : ℂ) • ((kappa : ℂ) • P)) = _
      rw [smul_smul, ← add_smul]
      push_cast
      rfl
    have hR : P*M⁻¹ = ((d : ℂ)⁻¹) • P := by
      have he : (((d : ℂ)⁻¹) • (P*M)) = P := by
        rw [hPM,smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne'),one_smul]
      calc
        _ = (((d : ℂ)⁻¹) • (P*M))*M⁻¹ := by rw [he]
        _ = _ := by rw [Matrix.smul_mul,Matrix.mul_assoc P, hM,mul_one]
    have hW : P*(A-1) = ((kappa-1 : ℝ) : ℂ)•P := by
      rw [mul_sub,hP,mul_one]
      calc
        _ = ((kappa : ℂ)-1) • P := by rw [sub_smul, one_smul]
        _ = _ := by push_cast; rfl
    change L (logIntegrand A u) = (((kappa-1)/d : ℝ) : ℂ)
    rw [hL]
    change (P*((A-1)*M⁻¹)).trace = _
    rw [← Matrix.mul_assoc,hW, Matrix.smul_mul,hR,smul_smul,Matrix.trace_smul,htr,
      smul_eq_mul,mul_one,Complex.ofReal_div,div_eq_mul_inv]
  rw [H,intervalIntegral.integral_ofReal,scalar_log_integral hkappa]
  simp

private theorem lowRank_projector_sq_of_trace {ψ : Basis → ℂ}
    (h : (Matrix.vecMulVec ψ (star ψ)).trace = 1) :
    Matrix.vecMulVec ψ (star ψ) * Matrix.vecMulVec ψ (star ψ) = Matrix.vecMulVec ψ (star ψ) := by
  rw [Matrix.trace_vecMulVec,dotProduct_comm] at h
  rw [Matrix.vecMulVec_mul_vecMulVec,h,one_smul]

noncomputable def lowRankBellInput : Operator := lowRankSchmidtPure (1/2) (1/2)

theorem lowRankBellInput_trace : lowRankBellInput.trace = 1 :=
  lowRankSchmidt_pure_trace (by norm_num) (by norm_num) (by norm_num)

theorem lowRankBellInput_idem : lowRankBellInput * lowRankBellInput = lowRankBellInput :=
  lowRank_projector_sq_of_trace lowRankBellInput_trace

theorem lowRankBellAntisymmetric_idem :
    lowRankBellAntisymmetricProj * lowRankBellAntisymmetricProj = lowRankBellAntisymmetricProj :=
  lowRank_projector_sq_of_trace lowRankBellAntisymmetric_trace

theorem lowRankBell_pt_input :
    partialTranspose lowRankBellInput = (1/2 : ℂ) • (1 : Operator) - lowRankBellAntisymmetricProj := by
  have hc : ((Real.sqrt 2 : ℂ)^2) = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hInv : ((Real.sqrt 2 : ℂ)⁻¹)^2 = 1/2 := by rw [inv_pow,hc]; norm_num
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [lowRankBellInput, lowRankSchmidtPure, lowRankSchmidtVec, lowRankBellAntisymmetricProj,
      lowRankBellAntisymmetricVec, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply,
      partialTranspose, Complex.star_def] <;>
    ring_nf <;> rw [hInv] <;> norm_num

noncomputable def lowRankBellReg (e : ℝ) : Operator :=
  (((2+e)/12 : ℝ) : ℂ) • (1 : Operator) + (((1-e)/3 : ℝ) : ℂ) • lowRankBellInput

theorem lowRankBellReg_trace (e : ℝ) : (lowRankBellReg e).trace = 1 := by
  rw [lowRankBellReg,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,lowRankBellInput_trace,
    Matrix.trace_one]
  norm_num [Basis,Qubit,smul_eq_mul]
  push_cast
  ring

theorem lowRankBellReg_pt (e : ℝ) :
    partialTranspose (lowRankBellReg e) =
      (((4-e)/12 : ℝ) : ℂ) • (1 : Operator) - (((1-e)/3 : ℝ) : ℂ) • lowRankBellAntisymmetricProj := by
  have h : partialTranspose (1 : Operator) = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h₁ : i = k <;> by_cases h₂ : j = l <;>
      simp [partialTranspose,Matrix.one_apply,Prod.mk.injEq,h₁,h₂,eq_comm]
  have e₁ : partialTranspose (lowRankBellReg e) =
      (((2+e)/12 : ℝ) : ℂ) • partialTranspose (1 : Operator) +
        (((1-e)/3 : ℝ) : ℂ) • partialTranspose lowRankBellInput := rfl
  rw [e₁,h,lowRankBell_pt_input,smul_sub,smul_smul]
  push_cast
  module

theorem lowRankBellReg_strict {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) :
    isStrictPPT (lowRankBellReg e) := by
  refine ⟨lowRankBellReg_trace e, ?_,?_⟩
  · apply positiveDefinite_iff_matrix.mpr
    have hp : lowRankBellInput.PosSemidef := lowRankSchmidtPure_psd _ _
    have hec : 0 < (((2+e)/12 : ℝ) : ℂ) := by
      exact Complex.pos_iff.mpr ⟨by simp; linarith, by simp⟩
    have hed : 0 ≤ (((1-e)/3 : ℝ) : ℂ) := by
      exact Complex.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩
    exact ((Matrix.PosDef.one : (1 : Operator).PosDef).smul hec).add_posSemidef (hp.smul hed)
  · apply positiveDefinite_iff_matrix.mpr
    rw [lowRankBellReg_pt]
    have hQ := lowRankBellAntisymmetricProj_psd
    have hQh : (1-lowRankBellAntisymmetricProj).IsHermitian :=
      Matrix.isHermitian_one.sub hQ.isHermitian
    have hQsq : (1-lowRankBellAntisymmetricProj) * (1-lowRankBellAntisymmetricProj) =
        1-lowRankBellAntisymmetricProj := by
      simp only [sub_mul,mul_sub,mul_one,one_mul,lowRankBellAntisymmetric_idem]
      abel
    have hQp : (1-lowRankBellAntisymmetricProj).PosSemidef := by
      have hh := Matrix.posSemidef_conjTranspose_mul_self (1-lowRankBellAntisymmetricProj)
      rw [hQh.eq, hQsq] at hh
      exact hh
    have hep : 0 < ((e/4 : ℝ) : ℂ) := by
      exact Complex.pos_iff.mpr ⟨by simp; linarith, by simp⟩
    have hed : 0 ≤ (((1-e)/3 : ℝ) : ℂ) := by
      exact Complex.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩
    have hh := ((Matrix.PosDef.one : (1 : Operator).PosDef).smul hep).add_posSemidef (hQp.smul hed)
    have hE : ((e/4 : ℝ) : ℂ) • (1 : Operator) +
      (((1-e)/3 : ℝ) : ℂ) • (1-lowRankBellAntisymmetricProj) =
      (((4-e)/12 : ℝ) : ℂ) • (1 : Operator) -
        (((1-e)/3 : ℝ) : ℂ) • lowRankBellAntisymmetricProj := by
      rw [smul_sub]
      push_cast
      module
    exact hE ▸ hh

theorem lowRankBellReg_traceLog {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) :
    traceLog lowRankBellInput (lowRankBellReg e) = Real.log ((2-e)/4) := by
  have hAP := positiveDefinite_iff_matrix.mp (lowRankBellReg_strict he0 he1).2.1
  apply lowRank_traceLog_on_projector_eigenvalue lowRankBellInput_trace hAP (by linarith)
  rw [lowRankBellReg,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,lowRankBellInput_idem,← add_smul]
  push_cast
  congr 1
  ring

#print axioms lowRankBellReg_traceLog
end Vienna08
