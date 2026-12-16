module
public import Vienna08.LowRankBellStationaryCoordinates
public import Vienna08.LowRankBellGradientQuotient

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

private noncomputable def lowRankBellScaleCLM (σ : ℝ) : LowRankBellUnknown →L[ℝ] Coord :=
  let I := lowRankBellRadial.ker.subtypeL
  let IT : lowRankBellTangential →L[ℝ] lowRankBellRadial.ker := lowRankBellTangential.subtypeL
  let IV : lowRankBellTransverse →L[ℝ] lowRankBellRadial.ker := lowRankBellTransverse.subtypeL
  let F := ContinuousLinearMap.fst ℝ ℝ (lowRankBellTangential × lowRankBellTransverse)
  let P := ContinuousLinearMap.snd ℝ ℝ (lowRankBellTangential × lowRankBellTransverse)
  let T := ContinuousLinearMap.fst ℝ lowRankBellTangential lowRankBellTransverse
  let V := ContinuousLinearMap.snd ℝ lowRankBellTangential lowRankBellTransverse
  (I ∘L IT ∘L T ∘L P) + σ • (F.smulRight lowRankBellRadialVector + (I ∘L IV ∘L V ∘L P))

private theorem lowRankBellScaleCLM_eq_linear (σ : ℝ) (p : LowRankBellUnknown) :
    lowRankBellScaleCLM σ p = lowRankBellScaleLinear σ p := by
  rw [lowRankBell_scaleLinear_formula]
  rfl

/-- The three normalized partial stationary rows imply that the actual
tilted objective is stationary, once its exact local barrier decomposition
has been matched on the full chart. -/
theorem lowRankBell_actual_optimizer_of_normalized_rows {σ : ℝ} (hσ : 0 < σ)
    {z0 y : Coord} {x : LowRankBellUnknown}
    (B : LowRankBellUnknown → ℝ) (dB : LowRankBellUnknown →L[ℝ] ℝ)
    (hB : HasFDerivAt B dB x)
    (hlocal : (fun p => tiltedObjective lowRankBellInput σ⁻¹ y (lowRankBellChart z0 σ p)) =ᶠ[𝓝 x]
      (fun p => σ⁻¹ * entropyObjective lowRankBellInput (lowRankBellChart z0 σ p) + B p - Real.log σ))
    (hq : lowRankBellChart z0 σ x ∈ strictDomain pauliBasis)
    (H : Coord →L[ℝ] ℝ) (K : lowRankBellTransverse →L[ℝ] ℝ)
    (hH : σ • H = lowRank_bellEntropyGrad (lowRankBellChart z0 σ x) -
      lowRank_bellEntropyGrad (z0+lowRankBellTanDir x.2.1))
    (hFace : z0+lowRankBellTanDir x.2.1 ∈ lowRankBellLimitFaceInterior)
    (hK : ∀ w : lowRankBellTransverse, σ * K w = dB (0,0,w))
    (hu : lowRank_bellEntropyGrad (lowRankBellChart z0 σ x) lowRankBellRadialVector +
      dB (1,0,0) = 0)
    (ht : ∀ w : lowRankBellTangential, H (lowRankBellTanDir w) + dB (0,w,0) = 0)
    (hv : ∀ w : lowRankBellTransverse, H (lowRankBellTransDir w) + K w = 0) :
    lowRankBellChart z0 σ x = inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) y σ⁻¹ := by
  let q := lowRankBellChart z0 σ x
  let D := lowRankBellScaleCLM σ
  let F := lowRank_bellEntropyGrad q
  have hρ : lowRankBellInput.PosSemidef := lowRankSchmidtPure_psd (1/2) (1/2)
  have hChart : HasFDerivAt (lowRankBellChart z0 σ) D x := by
    change HasFDerivAt (lowRankBellChart z0 σ) D x
    have he : lowRankBellChart z0 σ = fun p => z0 + D p := by
      funext p
      rw [lowRankBell_chart_eq_affine,show D p = _ from lowRankBellScaleCLM_eq_linear σ p]
    rw [he]
    have h : HasFDerivAt (D : LowRankBellUnknown → Coord) D x :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := LowRankBellUnknown) (F := Coord) D
    exact HasFDerivAt.const_add (𝕜 := ℝ) (E := LowRankBellUnknown) (F := Coord) z0 h
  have hEnt : HasFDerivAt (entropyObjective lowRankBellInput) F q :=
    (lowRank_entropyObjective_analyticAt_positive _ hq.1).differentiableAt.hasFDerivAt
  let J := (σ⁻¹ • (F ∘L D)) + dB
  have hJ : HasFDerivAt (fun p => tiltedObjective lowRankBellInput σ⁻¹ y (lowRankBellChart z0 σ p)) J x :=
    (((hEnt.comp x hChart).const_mul σ⁻¹).add hB).sub_const (Real.log σ)
      |>.congr_of_eventuallyEq hlocal
  have hz : J = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨a,k,v⟩
    have hD : D (a,k,v) = lowRankBellTanDir k + σ • (a • lowRankBellRadialVector + lowRankBellTransDir v) :=
      (lowRankBellScaleCLM_eq_linear σ _).trans (lowRankBell_scaleLinear_formula σ _)
    have hdk : dB (a,k,v) = a*dB (1,0,0) + dB (0,k,0) + dB (0,0,v) := by
      have he : ((a,k,v) : LowRankBellUnknown) = a • ((1,0,0) : LowRankBellUnknown) + (0,k,0) + (0,0,v) := by
        ext <;> simp
      calc
        _ = dB (a • ((1,0,0) : LowRankBellUnknown) + (0,k,0) + (0,0,v)) := congrArg dB he
        _ = _ := by rw [map_add,map_add,map_smul]; rfl
    have hTan0 : lowRank_bellEntropyGrad (z0+lowRankBellTanDir x.2.1) (lowRankBellTanDir k) = 0 := by
      rw [lowRankBell_entropy_face_radial_gradient (positiveDefinite_iff_matrix.mpr hFace.2.1) hFace.1.2.1]
      simp [lowRankBellTanDir,LinearMap.mem_ker.mp k.1.property]
    have hTrans0 : lowRank_bellEntropyGrad (z0+lowRankBellTanDir x.2.1) (lowRankBellTransDir v) = 0 := by
      rw [lowRankBell_entropy_face_radial_gradient (positiveDefinite_iff_matrix.mpr hFace.2.1) hFace.1.2.1]
      simp [lowRankBellTransDir,LinearMap.mem_ker.mp v.1.property]
    have hkH := congrArg (fun f : Coord →L[ℝ] ℝ => f (lowRankBellTanDir k)) hH
    have hvH := congrArg (fun f : Coord →L[ℝ] ℝ => f (lowRankBellTransDir v)) hH
    change σ*H (lowRankBellTanDir k) = F (lowRankBellTanDir k) -
      lowRank_bellEntropyGrad (z0+lowRankBellTanDir x.2.1) (lowRankBellTanDir k) at hkH
    change σ*H (lowRankBellTransDir v) = F (lowRankBellTransDir v) -
      lowRank_bellEntropyGrad (z0+lowRankBellTanDir x.2.1) (lowRankBellTransDir v) at hvH
    rw [hTan0,sub_zero] at hkH
    rw [hTrans0,sub_zero] at hvH
    change σ⁻¹ * F (D (a,k,v)) + dB (a,k,v) = 0
    rw [hD,hdk,map_add,map_smul,map_add,map_smul,← hkH,← hvH,← hK]
    simp only [smul_eq_mul]
    have hclean : σ⁻¹ * (σ * H (lowRankBellTanDir k) +
        σ * (a * F lowRankBellRadialVector + σ * H (lowRankBellTransDir v))) =
        H (lowRankBellTanDir k) + a * F lowRankBellRadialVector + σ * H (lowRankBellTransDir v) := by
      field_simp [hσ.ne']
      <;> ring
    rw [hclean]
    change F lowRankBellRadialVector+dB (1,0,0)=0 at hu
    linarith only [congrArg (a * ·) hu,ht k,congrArg (σ * ·) (hv v)]
  have hm : IsMinOn (tiltedObjective lowRankBellInput σ⁻¹ y) (strictDomain pauliBasis) q := by
    apply tiltedObjective_isMinOn_of_stationary hρ (inv_nonneg.mpr hσ.le) hq
    intro v
    obtain ⟨w,hw⟩ := lowRankBell_scaleLinear_surjective hσ.ne' v
    have hw' : D w = v := (lowRankBellScaleCLM_eq_linear σ w).trans hw
    have hline : HasDerivAt (fun s : ℝ => x+s • w) w 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
    have hJ' : HasFDerivAt
        (fun p => tiltedObjective lowRankBellInput σ⁻¹ y (lowRankBellChart z0 σ p)) J
        (x+(0:ℝ) • w) := by simpa using hJ
    have d0 := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := LowRankBellUnknown) (E := ℝ) (0:ℝ) hJ' hline
    have he (s : ℝ) : lowRankBellChart z0 σ (x+s • w) = q+s • v := by
      rw [lowRankBell_chart_eq_affine,map_add,map_smul]
      rw [← lowRankBellScaleCLM_eq_linear,← lowRankBellScaleCLM_eq_linear]
      change z0+(D x+s • D w) = q+s • v
      rw [hw',← add_assoc,lowRankBellScaleCLM_eq_linear,← lowRankBell_chart_eq_affine]
    have d1 := hasDerivAt_tiltedObjective_line (ρ := lowRankBellInput) (t := σ⁻¹) (y := y) hq v
    have heq : (fun s : ℝ => tiltedObjective lowRankBellInput σ⁻¹ y (q+s • v)) =ᶠ[𝓝 0]
        (fun s => tiltedObjective lowRankBellInput σ⁻¹ y (lowRankBellChart z0 σ (x+s • w))) :=
      Filter.Eventually.of_forall fun s => by
        change tiltedObjective lowRankBellInput σ⁻¹ y (q+s • v) =
          tiltedObjective lowRankBellInput σ⁻¹ y (lowRankBellChart z0 σ (x+s • w))
        rw [he s]
    have d0' := d0.congr_of_eventuallyEq heq
    have hEq := d1.deriv.symm.trans d0'.deriv
    rw [hz,ContinuousLinearMap.zero_apply] at hEq
    dsimp [tiltedDirectional] at hEq ⊢
    linarith
  obtain ⟨m,hm',hu'⟩ := exists_unique_tiltedObjective_minimizer hρ (inv_nonneg.mpr hσ.le) y
  exact (hu' q ⟨hq,hm⟩).trans
    (hu' (inverseTiltedPath hρ y σ⁻¹) (inverseTiltedPath_min hρ y _ (inv_nonneg.mpr hσ.le))).symm

#print axioms lowRankBell_actual_optimizer_of_normalized_rows
end Vienna08
