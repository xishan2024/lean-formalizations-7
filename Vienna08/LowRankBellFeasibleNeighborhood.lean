module
public import Vienna08.LowRankBellRegularBarrier
public import Vienna08.LowRankBellSchurPosDef
public import Vienna08.LowRankBellStationaryCoordinates

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3800
set_option maxHeartbeats 1800000

noncomputable def lowRankBellCompletedCompression (q : Coord) : Operator :=
  let Q := lowRankBellAntisymmetricProj
  (1-Q)*partialTranspose (affineState pauliBasis q)*(1-Q)+Q

theorem lowRankBell_completed_compression_at_face {z : Coord}
    (hz : z ∈ lowRankBellLimitFace) :
    lowRankBellCompletedCompression z =
      partialTranspose (affineState pauliBasis z)+lowRankBellAntisymmetricProj := by
  let Q := lowRankBellAntisymmetricProj
  let T := partialTranspose (affineState pauliBasis z)
  have hT : T.IsHermitian := hermitian_iff_matrix.mp
    (partialTranspose_preserves_hermitian (affinePauli_hermitian z))
  have hQ : Q.IsHermitian := lowRankBellAntisymmetricProj_psd.isHermitian
  have hTQ : T*Q=0 := hz.2.2
  have hQT : Q*T=0 := by
    have he := congrArg Matrix.conjTranspose hTQ
    change (T*Q)ᴴ=0ᴴ at he
    simpa only [Matrix.conjTranspose_mul,hT.eq,hQ.eq,Matrix.conjTranspose_zero] using he
  change (1-Q)*T*(1-Q)+Q=T+Q
  rw [sub_mul,one_mul,hQT,sub_zero,mul_sub,mul_one,hTQ,sub_zero]

theorem lowRankBell_lower_block_of_completed (q : Coord) :
    (lowRankBellBlock (lowRankBellCompletedCompression q)).toBlocks₂₂ =
      lowRankBellPTCompression q := by
  unfold lowRankBellCompletedCompression
  dsimp only
  rw [lowRankBell_block_add,lowRankBell_block_mul,lowRankBell_block_mul,lowRankBell_block_sub,
    lowRankBell_block_one,lowRankBell_block_projection]
  ext i j
  let E : Matrix LowRankBellIndex LowRankBellIndex ℂ := Matrix.single (Sum.inl ()) (Sum.inl ()) 1
  change (((1-E)*lowRankBellPTBlock q*(1-E))+E) (Sum.inr i) (Sum.inr j) =
      lowRankBellPTBlock q (Sum.inr i) (Sum.inr j)
  simp only [E,Matrix.add_apply,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,sub_mul,one_mul,
    Matrix.mul_single_apply_of_ne _ _ _ _ _ (by simp : Sum.inr j ≠ (Sum.inl () : LowRankBellIndex)),
    Matrix.single_mul_apply_of_ne _ _ _ _ _ (by simp : Sum.inr i ≠ (Sum.inl () : LowRankBellIndex)),
    Matrix.single_apply,Sum.inl_ne_inr,false_and,if_false,sub_zero,add_zero]

theorem lowRankBell_completedCompression_open :
    IsOpen {p : Coord | positiveDefinite (lowRankBellCompletedCompression p)} := by
  let Q := lowRankBellAntisymmetricProj
  have hQc : Q.IsHermitian := lowRankBellAntisymmetricProj_psd.isHermitian
  have hC : (1-Q).IsHermitian := Matrix.isHermitian_one.sub hQc
  apply isOpen_positiveDefinite_family
  · intro i j
    change Continuous (fun p => ((1-Q)*partialTranspose (affineState pauliBasis p)*(1-Q)+Q) i j)
    simp only [Matrix.add_apply, Matrix.mul_apply]
    apply Continuous.add _ continuous_const
    apply continuous_finsetSum _ _
    intro k _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetSum _ _
    intro l _
    exact continuous_const.mul (continuous_affineState_entry pauliBasis (l.1,k.2) (k.1,l.2))
  · intro p
    apply hermitian_iff_matrix.mpr
    have hT := hermitian_iff_matrix.mp (partialTranspose_preserves_hermitian (affinePauli_hermitian p))
    change ((1-Q)*partialTranspose (affineState pauliBasis p)*(1-Q)+Q).IsHermitian
    have hh := Matrix.isHermitian_conjTranspose_mul_mul (1-Q) hT
    rw [hC.eq] at hh
    exact hh.add hQc

theorem lowRankBell_compression_pd_of_completed {q : Coord}
    (hq : (lowRankBellCompletedCompression q).PosDef) :
    (lowRankBellPTCompression q).PosDef := by
  rw [← lowRankBell_lower_block_of_completed]
  exact (lowRankBell_block_pd hq).submatrix Sum.inr_injective

theorem lowRankBell_tangent_neighborhood_from {z0 : Coord} {k : lowRankBellTangential}
    (hk : z0+lowRankBellTanDir k ∈ lowRankBellLimitFaceInterior) :
    ∀ᶠ l in 𝓝 k, z0+lowRankBellTanDir l ∈ lowRankBellLimitFaceInterior := by
  have ht : Tendsto (fun l : lowRankBellTangential => l-k) (𝓝 k) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds k hε] with l hl
    have hd : dist (l-k) 0 = dist l k := by
      change dist (lowRankBellTanDir l-lowRankBellTanDir k) (0 : Coord) =
        dist (lowRankBellTanDir l) (lowRankBellTanDir k)
      rw [dist_eq_norm,sub_zero,dist_eq_norm]
    exact hd.trans_lt hl
  have he (l : lowRankBellTangential) :
      z0+lowRankBellTanDir k + lowRankBellTanDir (l-k) = z0+lowRankBellTanDir l := by
    change z0+lowRankBellTanDir k + (lowRankBellTanDir l-lowRankBellTanDir k) = _
    abel
  have hh : ∀ᶠ l : lowRankBellTangential in 𝓝 k,
      z0+lowRankBellTanDir k + lowRankBellTanDir (l-k) ∈ lowRankBellLimitFaceInterior :=
    ht (lowRankBell_face_interior_open_in_tangent hk)
  exact hh.mono (fun l hl => he l ▸ hl)

#print axioms lowRankBell_compression_pd_of_completed
#print axioms lowRankBell_tangent_neighborhood_from
end Vienna08
