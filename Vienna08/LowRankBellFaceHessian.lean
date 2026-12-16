module
public import Vienna08.LowRankBellScaleDerivative
public import Vienna08.LowRankBellTangentFace
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

theorem lowRank_fderivGrad_eq_second_line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} {z : X} (hF : ContDiffAt ℝ 2 F z) (v : X) :
    (fderiv ℝ (fderiv ℝ F) z) v v = deriv (deriv (fun s : ℝ => F (z+s • v))) 0 := by
  let L := fun s : ℝ => z+s • v
  have hl {s : ℝ} : HasDerivAt L v s := by
    simpa only [L,id_eq,one_smul] using ((hasDerivAt_id s).smul_const v).const_add z
  have hl0 : L 0 = z := by simp [L]
  have hd := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z) (L 0) := hl0.symm ▸ hd.hasFDerivAt
  have d := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (E := X →L[ℝ] ℝ) (F := X) (0:ℝ) hd' hl
  have d2 : HasDerivAt (fun s => fderiv ℝ F (L s) v) ((fderiv ℝ (fderiv ℝ F) z) v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0:ℝ) d
  have hLc : Continuous L := by unfold L; fun_prop
  have hL_t : Tendsto L (𝓝 (0:ℝ)) (𝓝 z) := hl0 ▸ hLc.continuousAt.tendsto
  obtain ⟨N,hN,hC⟩ := hF.contDiffOn (m := 1) (by norm_num) (by simp)
  obtain ⟨S,hSN,hSO,hzS⟩ := mem_nhds_iff.mp hN
  have hg : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ F (L s) := by
    filter_upwards [hL_t (hSO.mem_nhds hzS)] with s hs
    exact ((hC.mono hSN).differentiableOn (by norm_num) (L s) hs).differentiableAt (hSO.mem_nhds hs)
  have he : (fun s => fderiv ℝ F (L s) v) =ᶠ[𝓝 (0:ℝ)] deriv (F ∘ L) := by
    filter_upwards [hg] with s hs
    exact (HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (E := ℝ) (F := X) s hs.hasFDerivAt hl).deriv.symm
  exact (d2.congr_of_eventuallyEq he.symm).deriv.symm

private theorem lowRank_eventually_diff_neg_logdet_line {A W : Operator}
    (h : ∀ᶠ t : ℝ in 𝓝 0, (A+t • W).PosDef) :
    ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ (fun s => -logDet (A+s • W)) t := by
  filter_upwards [h,eventually_eventually_nhds.mpr h] with t ht hte
  have hct : ContinuousAt (fun s : ℝ => t+s) 0 := by fun_prop
  have htn : Tendsto (fun s : ℝ => t+s) (𝓝 0) (𝓝 t) := by simpa using hct.tendsto
  have hh : ∀ᶠ s : ℝ in 𝓝 0, ((A+t • W)+s • W).PosDef := by
    filter_upwards [htn hte] with s hs
    change (A+(t+s) • W).PosDef at hs
    simpa only [add_smul,add_assoc] using hs
  have hd := (hasDerivAt_negLogDet_line ht hh).differentiableAt
  have hfun : (fun s : ℝ => -logDet ((A+t • W)+s • W)) =
      fun s => -logDet (A+(t+s) • W) := by
    funext s; rw [add_smul,add_assoc]
  rw [hfun] at hd
  have hd' : DifferentiableAt ℝ (fun s : ℝ => -logDet (A+(t+s) • W)) (t-t) := by
    simpa using hd
  have hc : DifferentiableAt ℝ (fun s : ℝ => s-t) t :=
    differentiableAt_id.sub_const t
  have he := DifferentiableAt.comp (𝕜 := ℝ) (E := ℝ) (F := ℝ) (G := ℝ)
    (f := fun s : ℝ => s-t) t hd' hc
  have hh : ((fun s : ℝ => -logDet (A+(t+s) • W)) ∘ (fun s => s-t)) =
      (fun s => -logDet (A+s • W)) := by
    funext s
    rw [Function.comp_apply,show t+(s-t)=s by ring]
  rwa [hh] at he

theorem lowRankBell_reducedBase_hessian_tangent_pos {y z : Coord}
    (hz : z ∈ lowRankBellLimitFaceInterior) (k : lowRankBellTangential) (hk : k ≠ 0) :
    let w := ((k.1 : lowRankBellRadial.ker) : Coord)
    0 < (fderiv ℝ (fderiv ℝ (lowRankBellReducedBase y)) z) w w := by
  let w := ((k.1 : lowRankBellRadial.ker) : Coord)
  let W := chartDirection pauliBasis w
  let A := affineState pauliBasis z
  let P := partialTranspose A + lowRankBellAntisymmetricProj
  let T := partialTranspose W
  let L := fun s : ℝ => z+s • w
  have hA : A.PosDef := hz.2.1
  have hP : P.PosDef := hz.2.2
  have hD := lowRankBell_pt_compression_pd_on_face hz
  have hR := lowRankBell_reducedBase_contDiffAt (n := 2) y z hA hD
  have hLn : ∀ᶠ s : ℝ in 𝓝 0, L s ∈ lowRankBellLimitFaceInterior := by
    have hct : ContinuousAt (fun s : ℝ => s • k) 0 := by fun_prop
    have ht : Tendsto (fun s : ℝ => s • k) (𝓝 0) (𝓝 0) := by simpa using hct.tendsto
    exact ht (lowRankBell_face_interior_open_in_tangent hz)
  have hAA : ∀ᶠ s : ℝ in 𝓝 0, (A+s • W).PosDef := by
    filter_upwards [hLn] with s hs
    have h := hs.2.1
    change (affineState pauliBasis (z+s • w)).PosDef at h
    rwa [affineState_add_direction] at h
  have hPP : ∀ᶠ s : ℝ in 𝓝 0, (P+s • T).PosDef := by
    filter_upwards [hLn] with s hs
    have h := hs.2.2
    change (partialTranspose (affineState pauliBasis (z+s • w))+
      lowRankBellAntisymmetricProj).PosDef at h
    rw [affineState_add_direction,partialTranspose_add_direction] at h
    convert h using 1
    simp only [P,T]
    abel
  let F := fun s : ℝ => -logDet (A+s • W)
  let G := fun s : ℝ => -logDet (P+s • T)
  let J := fun s : ℝ => -dot y z - s * dot y w
  have hEq : (lowRankBellReducedBase y ∘ L) =ᶠ[𝓝 0] (fun s => F s+G s+J s) := by
    filter_upwards [hLn] with s hs
    change lowRankBellReducedBase y (z+s • w) = F s+G s+J s
    unfold lowRankBellReducedBase
    rw [lowRankBell_compression_det_eq_completed hs.1]
    unfold F G J
    rw [affineState_add_direction,partialTranspose_add_direction]
    have he : partialTranspose A+s • T+lowRankBellAntisymmetricProj = P+s • T := by
      unfold P
      abel
    rw [he]
    have hdot : dot y (z+s • w)=dot y z+s * dot y w := by
      unfold dot
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hdot]
    unfold logDet
    ring
  have hJ (s : ℝ) : HasDerivAt J (-dot y w) s := by
    simpa [J,id_eq] using ((hasDerivAt_id s).mul_const (dot y w)).const_sub (-dot y z)
  have heD : deriv (lowRankBellReducedBase y ∘ L) =ᶠ[𝓝 0]
      (fun s => deriv F s+deriv G s-dot y w) := by
    filter_upwards [eventually_eventually_nhds.mpr hEq,
      lowRank_eventually_diff_neg_logdet_line hAA,lowRank_eventually_diff_neg_logdet_line hPP] with s hs hFs hGs
    have hh : (lowRankBellReducedBase y ∘ L) =ᶠ[𝓝 s] (fun s => F s+G s+J s) := hs
    rw [hh.deriv_eq]
    have hd := ((hFs.hasDerivAt.add hGs.hasDerivAt).add (hJ s)).deriv
    change deriv ((F+G)+J) s = _
    rw [sub_eq_add_neg]
    exact hd
  have dFG := ((hasDerivAt_deriv_negLogDet_line hA hAA).add
    (hasDerivAt_deriv_negLogDet_line hP hPP)).sub_const (dot y w)
  have hDD := (dFG.congr_of_eventuallyEq heD).deriv
  change 0 < (fderiv ℝ (fderiv ℝ (lowRankBellReducedBase y)) z) w w
  rw [lowRank_fderivGrad_eq_second_line hR]
  change 0 < deriv (deriv (lowRankBellReducedBase y ∘ L)) 0
  rw [hDD]
  have hW : W.IsHermitian := chartDirection_isHermitian w
  have hT : T.IsHermitian := hermitian_iff_matrix.mp
    (partialTranspose_preserves_hermitian (hermitian_iff_matrix.mpr hW))
  have hw : w ≠ 0 := fun h => hk (Subtype.ext (Subtype.ext h))
  exact add_pos_of_pos_of_nonneg
    (traceLogCurvature_pos Matrix.PosDef.one hA hW (chartDirection_ne_zero hw))
    (traceLogCurvature_nonneg Matrix.PosSemidef.one hP hT)

#print axioms lowRankBell_reducedBase_hessian_tangent_pos
end Vienna08
