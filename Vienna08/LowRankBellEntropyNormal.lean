module
public import Vienna08.LowRankBellComparator
public import Vienna08.LowRankResolventSpan

@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped ComplexOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 750000

private theorem lowRank_resolvent_eigen_factor {P A : Operator} (hA : A.PosDef)
    {k : ℝ} (hk : 0 < k) (hP : A*P = (k : ℂ) • P)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (logSegment A u)⁻¹ * P = (((1-u+u*k : ℝ) : ℂ)⁻¹) • P := by
  let M := logSegment A u
  let d := 1-u+u*k
  have hd : 0 < d := scalarLogSegment_pos hk hu
  have hMP : M*P = (d : ℂ) • P := by
    dsimp only [M,logSegment,d]
    simp only [Matrix.add_mul,Matrix.smul_mul,one_mul,hP]
    change (((1-u : ℝ) : ℂ) • P + (u : ℂ) • ((k : ℂ) • P)) = _
    rw [smul_smul, ← add_smul]
    push_cast
    rfl
  have hM : M⁻¹*M=1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (logSegment_isUnit hA hu))
  have hzero := Complex.ofReal_ne_zero.mpr hd.ne'
  have he : ((d : ℂ)⁻¹) • (M*P) = P := by
    rw [hMP,smul_smul,inv_mul_cancel₀ hzero,one_smul]
  calc
    _ = M⁻¹ * (((d : ℂ)⁻¹) • (M*P)) := by rw [he]
    _ = _ := by rw [Matrix.mul_smul,← Matrix.mul_assoc M⁻¹ M, hM,one_mul]

theorem lowRank_entropy_curvature_zero_iff_annihilates_eigenprojection {P A W : Operator}
    (hP : P.PosSemidef) (hA : A.PosDef) (hW : W.IsHermitian)
    {k : ℝ} (hk : 0 < k) (hAP : A*P = (k : ℂ) • P) :
    traceLogCurvature P A W = 0 ↔ W*P=0 := by
  let R : ℝ → Operator := fun u => (logSegment A u)⁻¹
  let Q : ℝ → Operator := fun u => P * (R u * W * R u * W * R u)
  have hR (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : (R u).PosDef := (logSegment_posDef hA hu).inv
  have hRQ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      W*R u*P = (((1-u+u*k : ℝ) : ℂ)⁻¹) • (W*P) := by
    rw [Matrix.mul_assoc, lowRank_resolvent_eigen_factor hA hk hAP hu, Matrix.mul_smul]
  constructor
  · intro hzero
    by_contra hWP
    have hp : 0 < (Q 1).trace.re := by
      have hn := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hP
        (resolventHessian_psd (hR 1 (by norm_num)).posSemidef hW))).1
      refine lt_of_le_of_ne hn ?_
      intro he
      have hh := resolventEnergy_zero_implies_annihilation hP
        (hR 1 (by norm_num)) hW he.symm
      rw [hRQ 1 (by norm_num)] at hh
      have hsc : (((1-(1:ℝ)+1*k : ℝ) : ℂ)⁻¹) ≠ 0 := by
        simp [Complex.ofReal_ne_zero.mpr hk.ne']
      exact hWP ((smul_eq_zero.mp hh).resolve_left hsc)
    have hRc : ContinuousOn R (Icc (0:ℝ) 1) := continuousOn_logSegment_inv hA
    have hQc : ContinuousOn Q (Icc (0:ℝ) 1) :=
      continuousOn_const.mul ((((hRc.mul continuousOn_const).mul hRc).mul continuousOn_const).mul hRc)
    have htr : ContinuousOn (fun u => (Q u).trace.re) (Icc (0:ℝ) 1) := by
      apply Complex.continuous_re.comp_continuousOn
      simp only [Matrix.trace,Matrix.diag]
      exact continuousOn_finsetSum _ fun i _ => (operatorEntry i i).continuous.comp_continuousOn hQc
    have hpos : 0 < traceLogCurvature P A W := by
      unfold traceLogCurvature
      exact intervalIntegral.integral_pos (by norm_num)
        ((continuous_const.mul continuous_id).continuousOn.mul htr)
        (fun u hu => mul_nonneg (by linarith [hu.1])
          (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hP
            (resolventHessian_psd (hR u ⟨hu.1.le,hu.2⟩).posSemidef hW))).1)
        ⟨1,by norm_num,by positivity⟩
    exact hpos.ne' hzero
  · intro hWP
    unfold traceLogCurvature
    calc
      _ = ∫ _u in (0:ℝ)..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        have hu' := (uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one)) ▸ hu
        have hh := hRQ u hu'
        rw [hWP,smul_zero] at hh
        have hRR : (R u).IsHermitian := (hR u hu').isHermitian
        have hP' : P.IsHermitian := hP.isHermitian
        have hz : P*R u*W=0 := by
          have hh' := congrArg Matrix.conjTranspose hh
          simpa only [Matrix.conjTranspose_mul,hRR.eq,hW.eq,hP'.eq,
            Matrix.conjTranspose_zero,Matrix.mul_assoc] using hh'
        have hqz : Q u = 0 := by
          dsimp [Q]
          calc
            _ = (P*R u*W)*R u*W*R u := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hz,zero_mul,zero_mul,zero_mul]
        change (2*u)*(Q u).trace.re = 0
        rw [hqz,Matrix.trace_zero,Complex.zero_re,mul_zero]
      _ = 0 := intervalIntegral.integral_zero

#print axioms lowRank_entropy_curvature_zero_iff_annihilates_eigenprojection
end Vienna08
