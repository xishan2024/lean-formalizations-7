module
public import Vienna08.LowRankSchmidtLimit

@[expose] public section
open Matrix Set
open scoped ComplexOrder
namespace Vienna08

noncomputable def lowRankBellAntisymmetricVec (i : Basis) : ℂ :=
  if i = (0,1) then (Real.sqrt (1/2) : ℂ)
  else if i = (1,0) then -(Real.sqrt (1/2) : ℂ) else 0

noncomputable def lowRankBellAntisymmetricProj : Operator :=
  Matrix.vecMulVec lowRankBellAntisymmetricVec (star lowRankBellAntisymmetricVec)

theorem lowRankBellAntisymmetricProj_psd : lowRankBellAntisymmetricProj.PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem lowRankBell_partialTranspose_face_trace {A : Operator} (hA : A.trace = 1) :
    (lowRankBellAntisymmetricProj * partialTranspose A).trace.re =
      1/2 - (lowRankSchmidtPure (1/2) (1/2) * A).trace.re := by
  have hx : Real.sqrt ((1/2:ℝ)*(1/2)) = 1/2 := by
    rw [← pow_two, Real.sqrt_sq (by norm_num)]
  have hy := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [lowRankSchmidtPure_trace_mul (by norm_num) (by norm_num),hx]
  have ht := congrArg Complex.re hA
  simp only [Matrix.trace, Matrix.diag,Complex.re_sum] at ht
  norm_num [Basis,Qubit,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.add_re] at ht
  simp only [Matrix.trace, Matrix.diag,Matrix.mul_apply,Complex.re_sum]
  norm_num [Basis,Qubit,Fintype.sum_prod_type,Fin.sum_univ_two,lowRankBellAntisymmetricProj,
    lowRankBellAntisymmetricVec,partialTranspose,Matrix.vecMulVec,Pi.star_apply,
    Complex.star_def,Complex.mul_re,Complex.mul_im]
  linear_combination ht/2 + hy *
    ((A (0,1) (0,1)).re + (A (1,0) (1,0)).re - (A (0,0) (1,1)).re - (A (1,1) (0,0)).re) / 4

theorem lowRankBell_exposed_face_leakage (y : Coord) (hy : y ∈ initialTiltBall)
    {t : ℝ} (ht : 0 < t) :
    let hρ := lowRankSchmidtPure_psd (1/2) (1/2)
    ((lowRankBellAntisymmetricProj * partialTranspose
      (affineState pauliBasis (inverseTiltedPath hρ y t))).trace).re ≤ 124/t := by
  let ρ := lowRankSchmidtPure (1/2) (1/2)
  let hρ : ρ.PosSemidef := lowRankSchmidtPure_psd (1/2) (1/2)
  let q := inverseTiltedPath hρ y t
  change (lowRankBellAntisymmetricProj * partialTranspose (affineState pauliBasis q)).trace.re ≤ _
  have htraceA : (affineState pauliBasis q).trace = 1 := affinePauli_trace q
  rw [lowRankBell_partialTranspose_face_trace htraceA]
  have htr : ρ.trace = 1 := lowRankSchmidt_pure_trace (by norm_num) (by norm_num) (by norm_num)
  have hs : 0 < (1/2 : ℝ) := by norm_num
  have htangent := entropyObjective_tangent_support_bound hρ htr
    (inverseTiltedPath_min hρ y t ht.le).1 hs
  have hgap := lowRankSchmidt_path_entropy_upper hs hs (by norm_num) y hy ht
  have hLog : lowRankSchmidtEntropy (1/2) (1/2) = -Real.log (1/2 : ℝ) := by
    unfold lowRankSchmidtEntropy
    ring
  rw [hLog] at hgap
  norm_num [div_eq_mul_inv] at htangent
  have hr : 248/t = (2:ℝ) * (124/t) := by ring
  linarith only [htangent,hgap,hr]

#print axioms lowRankBell_exposed_face_leakage
end Vienna08
