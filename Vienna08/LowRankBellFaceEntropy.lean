module
public import Vienna08.LowRankBellLogAnalytic
public import Vienna08.LowRankBellCoordinates

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

theorem lowRank_log_times_eigenspace {A P : Operator} (hA : A.PosDef)
    {s : ℝ} (he : A*P = (s:ℂ) • P) :
    resolventLog A * P = (Real.log s : ℂ) • P := by
  let U := hA.isHermitian.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ Operator U
  let B := F.symm P
  let a := hA.isHermitian.eigenvalues
  let D : Operator := Matrix.diagonal fun i => (a i : ℂ)
  let L : Operator := Matrix.diagonal fun i => (Real.log (a i) : ℂ)
  have hD : F D = A := hA.isHermitian.spectral_theorem.symm
  have hL : F L = resolventLog A := (resolventLog_eq_cfc hA).symm
  have hB : F B = P := F.apply_symm_apply P
  have hEq : D * B = (s:ℂ) • B := by
    apply F.injective
    change F (D*B) = F ((s:ℂ) • B)
    have hSM : F ((s:ℂ) • B) = (s:ℂ) • F B := F.toAlgEquiv.toLinearMap.map_smul (s:ℂ) B
    rw [hSM]
    have hM : F (D*B) = F D * F B := F.toAlgEquiv.map_mul _ _
    rw [hM,hD,hB,he]
  have hh : L * B = (Real.log s : ℂ) • B := by
    ext i j
    have hij := congrFun (congrFun hEq i) j
    change (D*B) i j = ((s:ℂ) • B) i j at hij
    change (L*B) i j = ((Real.log s : ℂ) • B) i j
    simp only [D,L,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul] at hij ⊢
    by_cases h : a i = s
    · rw [h]
    · have hn : ((a i : ℝ) : ℂ) - (s:ℂ) ≠ 0 := sub_ne_zero.mpr
        (fun he => h (Complex.ofReal_injective he))
      have hBz : B i j = 0 := (mul_eq_zero.mp (show (((a i : ℝ) : ℂ)-(s:ℂ))*B i j=0 by
        rw [sub_mul,hij,sub_self])).resolve_left hn
      simp [hBz]
  calc
    _ = F L * F B := by rw [hL,hB]
    _ = F (L*B) := (F.toAlgEquiv.map_mul _ _).symm
    _ = _ := by
      rw [hh]
      have hSM : F ((Real.log s : ℂ) • B) = (Real.log s : ℂ) • F B :=
        F.toAlgEquiv.toLinearMap.map_smul _ _
      rw [hSM,hB]

theorem lowRankBell_entropy_face_radial_gradient {q : Coord}
    (hq : positiveDefinite (affineState pauliBasis q))
    (hEig : affineState pauliBasis q * lowRankBellInput = (1/2 : ℂ) • lowRankBellInput)
    (v : Coord) :
    fderiv ℝ (entropyObjective lowRankBellInput) q v = 2 * lowRankBellRadial v := by
  let P := lowRankBellInput
  let Q := lowRankBellAntisymmetricProj
  let A := affineState pauliBasis q
  let W := chartDirection pauliBasis v
  let J := fun t : ℝ => entropyObjective P (q + t • v)
  let L := fun t : ℝ => -(Real.log (1/2 : ℝ)) + 2*t*lowRankBellRadial v
  have hρ : P.PosSemidef := lowRankSchmidtPure_psd (1/2) (1/2)
  have hA := positiveDefinite_iff_matrix.mp hq
  have hEig' : A*P = (((1/2:ℝ) : ℂ)) • P := by norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; exact hEig
  have hv : J 0 = -Real.log (1/2:ℝ) := by
    change entropyObjective P (q+(0:ℝ) • v) = _
    rw [zero_smul,add_zero]
    unfold entropyObjective traceLog
    rw [Matrix.trace_mul_comm,lowRank_log_times_eigenspace hA hEig',
      Matrix.trace_smul,lowRankBellInput_trace]
    change -(((Real.log (1/2:ℝ) : ℝ) : ℂ)*1).re = _
    rw [mul_one,Complex.ofReal_re]
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), positiveDefinite (affineState pauliBasis (q+t • v)) := by
    have hct : ContinuousAt (fun t : ℝ => q+t • v) 0 := by fun_prop
    have ht : Tendsto (fun t : ℝ => q+t • v) (𝓝 0) (𝓝 q) := by
      simpa using hct.tendsto
    exact ht (positivePauliDomain_open.mem_nhds hq)
  have htr0 : (Q * partialTranspose A).trace.re = 0 := by
    change (Q * partialTranspose (affineState pauliBasis q)).trace.re = 0
    rw [lowRankBell_partialTranspose_face_trace (show (affineState pauliBasis q).trace = 1 from affinePauli_trace q),Matrix.trace_mul_comm]
    change 1/2 - (A*P).trace.re = 0
    rw [hEig',Matrix.trace_smul,show P.trace=1 from lowRankBellInput_trace]
    norm_num
  have hloc : IsLocalMin (fun t => J t-L t) 0 := by
    filter_upwards [hnear] with t ht
    have ht' := positiveDefinite_iff_matrix.mp ht
    have hm := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hρ
      (matrix_log_tangent_psd ht' (show 0 < (1/2:ℝ) by norm_num)))).1
    have htrace := lowRankBell_partialTranspose_face_trace (show (affineState pauliBasis (q+t • v)).trace = 1 from affinePauli_trace _)
    rw [affineState_add_direction,partialTranspose_add_direction,mul_add,Matrix.mul_smul,
      Matrix.trace_add,Matrix.trace_smul,Complex.add_re,htr0,zero_add] at htrace
    have hs : ((t • (Q * partialTranspose W).trace) : ℂ).re = t*lowRankBellRadial v := by
      rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      rfl
    change ((t • (Q * partialTranspose W).trace) : ℂ).re = _ at htrace
    rw [hs,← affineState_add_direction] at htrace
    change t*lowRankBellRadial v = 1/2-(P*affineState pauliBasis (q+t • v)).trace.re at htrace
    have hP_tr : P.trace=1 := lowRankBellInput_trace
    simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,
      Matrix.trace_add,Matrix.trace_smul,hP_tr,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,zero_mul,sub_zero,mul_one,
      Complex.add_re,Complex.sub_re] at hm
    change J 0-L 0 ≤ J t-L t
    rw [hv]
    dsimp [L]
    change _ ≤ -(P * resolventLog (affineState pauliBasis (q+t • v))).trace.re - _
    norm_num at hm ⊢
    linarith only [hm,htrace]
  have hd := (lowRank_entropyObjective_analyticAt_positive P hq).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => q+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  have hJ : HasDerivAt J (fderiv ℝ (entropyObjective P) q v) 0 := by
    have h0 : q+(0:ℝ) • v=q := by simp
    have hd' : HasFDerivAt (entropyObjective P) (fderiv ℝ (entropyObjective P) q) (q+(0:ℝ) • v) := h0.symm ▸ hd
    exact hd'.comp_hasDerivAt 0 hline
  have hL : HasDerivAt L (2*lowRankBellRadial v) 0 := by
    convert (((hasDerivAt_id (0:ℝ)).const_mul (2:ℝ)).mul_const (lowRankBellRadial v)).const_add
      (-(Real.log (1/2:ℝ))) using 1 <;> simp [L]
  have hz := (hJ.sub hL).deriv.symm.trans hloc.deriv_eq_zero
  exact sub_eq_zero.mp hz

#print axioms lowRankBell_entropy_face_radial_gradient
end Vienna08
