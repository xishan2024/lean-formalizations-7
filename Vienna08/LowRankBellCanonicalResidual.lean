module
public import Vienna08.LowRankBellNormalizedResidual

@[expose] public section
open Matrix Set Filter Metric
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

noncomputable def lowRankBellCanonicalH :
    LowRankBellGradientParameter → Coord →L[ℝ] ℝ :=
  Classical.choose lowRankBell_entropy_gradient_division

theorem lowRankBell_canonicalH_spec :
    ContDiffOn ℝ 1 lowRankBellCanonicalH lowRankBellGradientDomain ∧
      (∀ p ∈ lowRankBellGradientDomain,
        p.1 • lowRankBellCanonicalH p = lowRank_bellEntropyGrad (p.2.1+p.1 • p.2.2) -
          lowRank_bellEntropyGrad p.2.1) ∧
      (∀ z w, z ∈ positivePauliDomain → lowRankBellCanonicalH (0,z,w) =
        fderiv ℝ lowRank_bellEntropyGrad z w) :=
  Classical.choose_spec lowRankBell_entropy_gradient_division

noncomputable def lowRankBellTransPartial (z0 : Coord) (p : LowRankBellSystemInput) :
    lowRankBellTransverse →L[ℝ] ℝ :=
  fderiv ℝ (lowRankBellExpandedBarrier z0) p ∘L lowRankBellSystemInTrans

noncomputable def lowRankBellCanonicalK (z0 : Coord) (p : LowRankBellSystemInput) :
    lowRankBellTransverse →L[ℝ] ℝ :=
  if p.1 = 0 then fderiv ℝ (lowRankBellTransPartial z0) p (1,0)
  else p.1⁻¹ • lowRankBellTransPartial z0 p

theorem lowRankBell_canonicalK_mul {z0 : Coord} {p : LowRankBellSystemInput} (h : p.1 ≠ 0) :
    p.1 • lowRankBellCanonicalK z0 p = lowRankBellTransPartial z0 p := by
  rw [lowRankBellCanonicalK,if_neg h,smul_smul,mul_inv_cancel₀ h,one_smul]

theorem lowRankBell_canonicalK_contDiffOn (z0 : Coord) {S : Set LowRankBellSystemInput}
    (hS : IsOpen S)
    (hshape : ∀ p ∈ S, ∀ t ∈ Icc (0:ℝ) 1, (t*p.1,p.2) ∈ S)
    (hB : ContDiffOn ℝ 3 (lowRankBellExpandedBarrier z0) S) :
    ContDiffOn ℝ 1 (lowRankBellCanonicalK z0) S := by
  have hZ : ∀ x : Coord × LowRankBellUnknown, (0,x) ∈ S →
      fderiv ℝ (lowRankBellExpandedBarrier z0) (0,x) ∘L lowRankBellSystemInTrans = 0 :=
    fun x hx => lowRankBell_expandedBarrier_trans_grad_zero
      ((hB.differentiableOn (by norm_num)) (0,x) hx |>.differentiableAt (hS.mem_nhds hx))
  obtain ⟨K,hK,hMul,hZero⟩ :=
    lowRank_div_partial_fderiv (X := Coord × LowRankBellUnknown) (V := lowRankBellTransverse)
      hS hshape hB lowRankBellSystemInTrans hZ
  apply hK.congr
  intro p hp
  rcases p with ⟨σ,w⟩
  by_cases hσ : σ = 0
  · subst σ
    rw [hZero w hp]
    simp only [lowRankBellCanonicalK,Prod.fst,if_pos rfl]
    rfl
  · have hh := congrArg (fun m : lowRankBellTransverse →L[ℝ] ℝ => σ⁻¹ • m) (hMul (σ,w) hp)
    simp only [Prod.fst,smul_smul,inv_mul_cancel₀ hσ,one_smul] at hh
    rw [hh,lowRankBellCanonicalK,if_neg hσ]
    rfl

noncomputable def lowRankBellCanonicalResidual (z0 : Coord) :
    LowRankBellSystemInput → LowRankBellSystemOutput :=
  lowRankBellNormalizedResidual z0 lowRankBellCanonicalH (lowRankBellCanonicalK z0)

private theorem lowRankBell_ball_scale_invariant {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) (r : ℝ) :
    ∀ p ∈ ball ((0:ℝ),x) r, ∀ t ∈ Icc (0:ℝ) 1, (t*p.1,p.2) ∈ ball ((0:ℝ),x) r := by
  intro p hp t ht
  simp only [mem_ball,Prod.dist_eq,dist_zero_right,Real.norm_eq_abs] at hp ⊢
  rw [abs_mul,abs_of_nonneg ht.1]
  exact max_lt ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt ((le_max_left _ _).trans_lt hp))
    ((le_max_right _ _).trans_lt hp)

theorem lowRankBell_canonicalResidual_contDiffAt {z0 : Coord} {x : Coord × LowRankBellUnknown}
    (hFace : z0+lowRankBellTanDir x.2.2.1 ∈ lowRankBellLimitFaceInterior)
    (hu : 0 < x.2.1) : ContDiffAt ℝ 1 (lowRankBellCanonicalResidual z0) (0,x) := by
  let p0 : LowRankBellSystemInput := (0,x)
  let z := z0+lowRankBellTanDir x.2.2.1
  have hQ : lowRankBellRegularQ (lowRankBellExpand z0 p0) = z := by
    simp [lowRankBellExpand,lowRankBellScaledCoordinates,p0,z]
  have hF : lowRankBellRegularFactor (lowRankBellExpand z0 p0) = x.2.1 := by
    simp [lowRankBellRegularFactor,lowRankBellExpand,p0]
  have hA : (affineState pauliBasis (lowRankBellRegularQ (lowRankBellExpand z0 p0))).PosDef := by
    rw [hQ]; exact hFace.2.1
  have hD : (lowRankBellPTCompression (lowRankBellRegularQ (lowRankBellExpand z0 p0))).PosDef := by
    rw [hQ]; exact lowRankBell_pt_compression_pd_on_face hFace
  have hB : ContDiffAt ℝ 3 (lowRankBellExpandedBarrier z0) p0 :=
    (lowRankBell_regularBarrier_contDiffAt (lowRankBellExpand z0 p0) hA hD (hF.symm ▸ hu)).comp
      p0 (lowRankBell_expand_contDiff z0).contDiffAt
  obtain ⟨N,hN,hNB⟩ := hB.contDiffOn (m := 3) le_rfl (by simp)
  have hEP : lowRankBellEntropyParameter z0 p0 ∈ lowRankBellGradientDomain := by
    have hh : z ∈ positivePauliDomain := positiveDefinite_iff_matrix.mpr hFace.2.1
    exact ⟨hh,by simpa [lowRankBellEntropyParameter,p0,z] using hh⟩
  have ho : IsOpen ((lowRankBellEntropyParameter z0) ⁻¹' lowRankBellGradientDomain) :=
    lowRankBell_gradient_domain_open.preimage
      (lowRankBell_entropyParameter_contDiff (n := 1) z0).continuous
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hN (ho.mem_nhds hEP))
  let S := ball p0 r
  have hSB : ContDiffOn ℝ 3 (lowRankBellExpandedBarrier z0) S :=
    hNB.mono (fun _ hw => (hrS hw).1)
  have hSdom : MapsTo (lowRankBellEntropyParameter z0) S lowRankBellGradientDomain :=
    fun _ hw => (hrS hw).2
  exact (lowRankBell_normalized_residual_contDiffOn z0 isOpen_ball hSB
    lowRankBell_canonicalH_spec.1 hSdom
    (lowRankBell_canonicalK_contDiffOn z0 isOpen_ball (lowRankBell_ball_scale_invariant x r) hSB))
      |>.contDiffAt (ball_mem_nhds _ hr)

#print axioms lowRankBell_canonicalResidual_contDiffAt
end Vienna08
