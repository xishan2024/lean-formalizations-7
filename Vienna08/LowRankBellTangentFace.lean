module
public import Vienna08.LowRankBellActualSchur

@[expose] public section
open Matrix Set Filter
open scoped Topology MatrixOrder ComplexOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

private theorem lowRank_rankOne_compress_trace {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (W : Matrix ι ι ℂ) :
    let P := Matrix.vecMulVec v (star v)
    P * W * P = (P*W).trace • P := by
  dsimp only
  rw [Matrix.vecMulVec_mul,Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_vecMulVec,Matrix.vecMulVec_smul]
  rw [dotProduct_comm]

private theorem lowRank_rankOne_compress_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (W : Matrix ι ι ℂ) (hW : W.IsHermitian)
    (hCross : (1-Matrix.vecMulVec v (star v))*W*Matrix.vecMulVec v (star v) = 0)
    (hTrace : (Matrix.vecMulVec v (star v)*W).trace.re = 0) :
    W * Matrix.vecMulVec v (star v) = 0 := by
  let P := Matrix.vecMulVec v (star v)
  have hP : P.IsHermitian := (Matrix.posSemidef_vecMulVec_self_star v).isHermitian
  have hTr := Matrix.trace_conjTranspose (P*W)
  rw [Matrix.conjTranspose_mul,hP.eq,hW.eq,Matrix.trace_mul_comm W P] at hTr
  have hz : (P*W).trace = 0 := by
    apply Complex.ext
    · exact hTrace
    · have hi := congrArg Complex.im hTr
      change ((P*W).trace).im = (star (P*W).trace).im at hi
      simp at hi
      simp only [Complex.zero_im]
      linarith
  change W*P=0
  change (1-P)*W*P=0 at hCross
  rw [sub_mul,one_mul,sub_mul,lowRank_rankOne_compress_trace,show (P*W).trace=0 from hz,
    zero_smul,sub_zero] at hCross
  exact hCross

theorem lowRankBell_tangent_annihilates (k : lowRankBellTangential) :
    let w := ((k.1 : lowRankBellRadial.ker) : Coord)
    chartDirection pauliBasis w * lowRankBellInput = 0 ∧
      partialTranspose (chartDirection pauliBasis w) * lowRankBellAntisymmetricProj = 0 := by
  let w := ((k.1 : lowRankBellRadial.ker) : Coord)
  let W := chartDirection pauliBasis w
  let P := lowRankBellInput
  let Q := lowRankBellAntisymmetricProj
  have hw := LinearMap.mem_ker.mp k.1.property
  change (Q*partialTranspose W).trace.re = 0 at hw
  have hCross := LinearMap.mem_ker.mp k.property
  change ((1-P)*W*P,(1-Q)*partialTranspose W*Q) = 0 at hCross
  have hA := lowRankBell_partialTranspose_face_trace
    (show (affineState pauliBasis (0+w)).trace=1 from affinePauli_trace _)
  have h0 := lowRankBell_partialTranspose_face_trace
    (show (affineState pauliBasis 0).trace=1 from affinePauli_trace _)
  have he : affineState pauliBasis (0+w) = affineState pauliBasis 0 + W := by
    simpa [W] using affineState_add_direction pauliBasis 0 w 1
  rw [he] at hA
  change (Q * partialTranspose (affineState pauliBasis 0 + W)).trace.re = 1/2 -
    (P * (affineState pauliBasis 0 + W)).trace.re at hA
  change (Q * partialTranspose (affineState pauliBasis 0)).trace.re = 1/2 -
    (P * (affineState pauliBasis 0)).trace.re at h0
  have hPT : partialTranspose (affineState pauliBasis 0 + W) =
      partialTranspose (affineState pauliBasis 0) + partialTranspose W := rfl
  rw [hPT,mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,Complex.add_re,Complex.add_re,hw] at hA
  have htr : (P*W).trace.re=0 := by linarith only [hA,h0]
  have hW : W.IsHermitian := chartDirection_isHermitian w
  have hWh : (partialTranspose W).IsHermitian := hermitian_iff_matrix.mp
    (partialTranspose_preserves_hermitian (hermitian_iff_matrix.mpr hW))
  exact ⟨lowRank_rankOne_compress_zero _ W hW (congrArg Prod.fst hCross) htr,
    lowRank_rankOne_compress_zero _ (partialTranspose W) hWh (congrArg Prod.snd hCross) hw⟩

/-- Tangent displacements preserve both face equalities exactly (positivity is
a distinct open condition in the compressed block and the original state). -/
theorem lowRankBell_face_equalities_of_tangent_add {z : Coord} (hz : z ∈ lowRankBellLimitFace)
    (k : lowRankBellTangential) (s : ℝ) :
    let q := z+s • ((k.1 : lowRankBellRadial.ker) : Coord)
    affineState pauliBasis q * lowRankBellInput = (1/2:ℂ) • lowRankBellInput ∧
      partialTranspose (affineState pauliBasis q) * lowRankBellAntisymmetricProj = 0 := by
  have hk := lowRankBell_tangent_annihilates k
  dsimp only
  rw [affineState_add_direction,partialTranspose_add_direction,add_mul,add_mul,Matrix.smul_mul,
    Matrix.smul_mul,hk.1,hk.2,smul_zero,add_zero,add_zero]
  exact hz.2

theorem lowRankBell_face_membership_of_equalities {q : Coord}
    (hA : (affineState pauliBasis q).PosDef)
    (hP : affineState pauliBasis q * lowRankBellInput = (1/2:ℂ) • lowRankBellInput)
    (hQ : partialTranspose (affineState pauliBasis q) * lowRankBellAntisymmetricProj = 0)
    (hT : (partialTranspose (affineState pauliBasis q)+lowRankBellAntisymmetricProj).PosDef) :
    q ∈ lowRankBellLimitFaceInterior := by
  let Q := lowRankBellAntisymmetricProj
  let T := partialTranspose (affineState pauliBasis q)
  have hTh : T.IsHermitian := hermitian_iff_matrix.mp
    (partialTranspose_preserves_hermitian (affinePauli_hermitian q))
  have hQh : Q.IsHermitian := lowRankBellAntisymmetricProj_psd.isHermitian
  have hQT : Q*T=0 := by
    have h := congrArg Matrix.conjTranspose hQ
    simpa [T,Q,Matrix.conjTranspose_mul,hQh.eq,hTh.eq] using h
  have hQQ : Q*Q=Q := lowRankBellAntisymmetric_idem
  have hH : (1-Q).IsHermitian := Matrix.isHermitian_one.sub hQh
  have hh : (1-Q)*(T+Q)*(1-Q)=T := by
    have h1 : (1-Q)*(T+Q)=T := by
      rw [mul_add,sub_mul,one_mul,hQT,sub_zero,sub_mul,one_mul,hQQ,sub_self,add_zero]
    rw [h1,mul_sub,mul_one,hQ,sub_zero]
  have hPSD := hT.posSemidef.conjTranspose_mul_mul_same (1-Q)
  rw [hH.eq,hh] at hPSD
  exact ⟨⟨⟨⟨positiveSemidefinite_iff_matrix.mpr hA.posSemidef, affinePauli_trace q⟩,
    positiveSemidefinite_iff_matrix.mpr hPSD⟩,hP,hQ⟩,hA,hT⟩

theorem lowRankBell_face_interior_open_in_tangent {z : Coord}
    (hz : z ∈ lowRankBellLimitFaceInterior) :
    ∀ᶠ k : lowRankBellTangential in 𝓝 0,
      z + ((k.1 : lowRankBellRadial.ker) : Coord) ∈ lowRankBellLimitFaceInterior := by
  let Q := lowRankBellAntisymmetricProj
  let f := fun k : lowRankBellTangential => z + ((k.1 : lowRankBellRadial.ker) : Coord)
  have hf : Continuous f := by fun_prop
  have h0 : f 0 = z := by simp [f]
  have ho : IsOpen {q : Coord | positiveDefinite (partialTranspose (affineState pauliBasis q)+Q)} := by
    apply isOpen_positiveDefinite_family
    · intro i j
      exact (continuous_affineState_entry pauliBasis (i.1,j.2) (j.1,i.2)).add continuous_const
    · intro q
      apply hermitian_iff_matrix.mpr
      exact (hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian
        (affinePauli_hermitian q))).add lowRankBellAntisymmetricProj_psd.isHermitian
  have ht : Tendsto f (𝓝 0) (𝓝 z) := h0 ▸ hf.continuousAt.tendsto
  filter_upwards [ht (positivePauliDomain_open.mem_nhds
      (positiveDefinite_iff_matrix.mpr hz.2.1)),
    ht (ho.mem_nhds (positiveDefinite_iff_matrix.mpr hz.2.2))] with k hkA hkT
  have he := lowRankBell_face_equalities_of_tangent_add hz.1 k 1
  dsimp only at he
  rw [one_smul] at he
  exact lowRankBell_face_membership_of_equalities
    (positiveDefinite_iff_matrix.mp hkA) he.1 he.2 (positiveDefinite_iff_matrix.mp hkT)

#print axioms lowRankBell_face_interior_open_in_tangent
end Vienna08
