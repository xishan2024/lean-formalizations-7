module
public import Vienna08.LowRankBellRegularBarrier
public import Vienna08.LowRankBellPartialQuotient
public import Vienna08.LowRankBellStationaryCoordinates
public import Vienna08.LowRankBellGradientQuotient
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section
open Matrix Set Filter Metric
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 2100000

abbrev LowRankBellSystemInput := ℝ × (Coord × LowRankBellUnknown)

abbrev LowRankBellSystemOutput := ℝ ×
  ((lowRankBellTangential →L[ℝ] ℝ) × (lowRankBellTransverse →L[ℝ] ℝ))

noncomputable instance lowRankBell_normDualTrans : NormedAddCommGroup (lowRankBellTransverse →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTransverse) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

noncomputable instance lowRankBell_normDualTan : NormedAddCommGroup (lowRankBellTangential →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTangential) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

noncomputable instance lowRankBell_normDualSystem : NormedAddCommGroup (LowRankBellSystemInput →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := LowRankBellSystemInput) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

noncomputable instance lowRankBell_spaceDualTrans : NormedSpace ℝ (lowRankBellTransverse →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTransverse) (F := ℝ) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

noncomputable instance lowRankBell_spaceDualTan : NormedSpace ℝ (lowRankBellTangential →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTangential) (F := ℝ) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

noncomputable instance lowRankBell_spaceDualSystem : NormedSpace ℝ (LowRankBellSystemInput →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := LowRankBellSystemInput) (F := ℝ) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

noncomputable instance lowRankBell_normTanCoord : NormedAddCommGroup (lowRankBellTangential →L[ℝ] Coord) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTangential) (F := Coord) (σ₁₂ := RingHom.id ℝ)

noncomputable instance lowRankBell_spaceTanCoord : NormedSpace ℝ (lowRankBellTangential →L[ℝ] Coord) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTangential) (F := Coord) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

noncomputable instance lowRankBell_normTransCoord : NormedAddCommGroup (lowRankBellTransverse →L[ℝ] Coord) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTransverse) (F := Coord) (σ₁₂ := RingHom.id ℝ)

noncomputable instance lowRankBell_spaceTransCoord : NormedSpace ℝ (lowRankBellTransverse →L[ℝ] Coord) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTransverse) (F := Coord) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

noncomputable instance lowRankBell_normTanSystem : NormedAddCommGroup (lowRankBellTangential →L[ℝ] LowRankBellSystemInput) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTangential) (F := LowRankBellSystemInput) (σ₁₂ := RingHom.id ℝ)

noncomputable instance lowRankBell_spaceTanSystem : NormedSpace ℝ (lowRankBellTangential →L[ℝ] LowRankBellSystemInput) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTangential) (F := LowRankBellSystemInput) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

noncomputable def lowRankBellExpand (z0 : Coord) (p : LowRankBellSystemInput) :
    LowRankBellBarrierParameter :=
  (p.1,p.2.1,z0 + lowRankBellTanDir p.2.2.2.1,p.2.2.1,p.2.2.2.2)

noncomputable abbrev lowRankBellExpandedBarrier (z0 : Coord) :=
  lowRankBellRegularBarrier ∘ lowRankBellExpand z0

noncomputable def lowRankBellEntropyParameter (z0 : Coord) (p : LowRankBellSystemInput) :
    LowRankBellGradientParameter :=
  (p.1,z0+lowRankBellTanDir p.2.2.2.1,
    p.2.2.1 • lowRankBellRadialVector + lowRankBellTransDir p.2.2.2.2)

noncomputable def lowRankBellTanCLM : lowRankBellTangential →L[ℝ] Coord :=
  lowRankBellRadial.ker.subtypeL.comp lowRankBellTangential.subtypeL

noncomputable def lowRankBellTransCLM : lowRankBellTransverse →L[ℝ] Coord :=
  lowRankBellRadial.ker.subtypeL.comp lowRankBellTransverse.subtypeL

noncomputable def lowRankBellSystemInTan : lowRankBellTangential →L[ℝ] LowRankBellSystemInput :=
  (ContinuousLinearMap.inr ℝ ℝ (Coord × LowRankBellUnknown)).comp
    ((ContinuousLinearMap.inr ℝ Coord LowRankBellUnknown).comp
      ((ContinuousLinearMap.inr ℝ ℝ (lowRankBellTangential × lowRankBellTransverse)).comp
        (ContinuousLinearMap.inl ℝ lowRankBellTangential lowRankBellTransverse)))

noncomputable def lowRankBellSystemInTrans : lowRankBellTransverse →L[ℝ] LowRankBellSystemInput :=
  (ContinuousLinearMap.inr ℝ ℝ (Coord × LowRankBellUnknown)).comp
    ((ContinuousLinearMap.inr ℝ Coord LowRankBellUnknown).comp
      ((ContinuousLinearMap.inr ℝ ℝ (lowRankBellTangential × lowRankBellTransverse)).comp
        (ContinuousLinearMap.inr ℝ lowRankBellTangential lowRankBellTransverse)))

theorem lowRankBell_expand_contDiff {n : WithTop ℕ∞} (z0 : Coord) :
    ContDiff ℝ n (lowRankBellExpand z0) := by
  have I : ContDiff ℝ n (lowRankBellTanCLM : lowRankBellTangential → Coord) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := lowRankBellTangential) (F := Coord)
      (n := n) lowRankBellTanCLM
  have hT : ContDiff ℝ n (fun p : LowRankBellSystemInput => lowRankBellTanDir p.2.2.2.1) :=
    I.comp (by fun_prop : ContDiff ℝ n (fun p : LowRankBellSystemInput => p.2.2.2.1))
  unfold lowRankBellExpand
  exact contDiff_fst.prodMk ((by fun_prop : ContDiff ℝ n (fun p : LowRankBellSystemInput => p.2.1)).prodMk
    ((contDiff_const.add hT).prodMk (by fun_prop)))

theorem lowRankBell_entropyParameter_contDiff {n : WithTop ℕ∞} (z0 : Coord) :
    ContDiff ℝ n (lowRankBellEntropyParameter z0) := by
  have I : ContDiff ℝ n (lowRankBellTanCLM : lowRankBellTangential → Coord) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := lowRankBellTangential) (F := Coord)
      (n := n) lowRankBellTanCLM
  have J : ContDiff ℝ n (lowRankBellTransCLM : lowRankBellTransverse → Coord) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := lowRankBellTransverse) (F := Coord)
      (n := n) lowRankBellTransCLM
  have hT : ContDiff ℝ n (fun p : LowRankBellSystemInput => lowRankBellTanDir p.2.2.2.1) :=
    I.comp (by fun_prop : ContDiff ℝ n (fun p : LowRankBellSystemInput => p.2.2.2.1))
  have hV : ContDiff ℝ n (fun p : LowRankBellSystemInput => lowRankBellTransDir p.2.2.2.2) :=
    J.comp (by fun_prop : ContDiff ℝ n (fun p : LowRankBellSystemInput => p.2.2.2.2))
  unfold lowRankBellEntropyParameter
  exact contDiff_fst.prodMk ((contDiff_const.add hT).prodMk
    (((by fun_prop : ContDiff ℝ n (fun p : LowRankBellSystemInput => p.2.2.1)).smul contDiff_const).add hV))

theorem lowRankBell_expandedBarrier_zero_trans_constant (z0 y : Coord) (u : ℝ)
    (k : lowRankBellTangential) (v v' : lowRankBellTransverse) :
    lowRankBellExpandedBarrier z0 (0,y,u,k,v) = lowRankBellExpandedBarrier z0 (0,y,u,k,v') := by
  simp [lowRankBellExpandedBarrier,lowRankBellExpand,lowRankBellRegularBarrier,
    lowRankBellRegularFactor,lowRankBellScaledCoordinates,Function.comp_def]

theorem lowRankBell_expandedBarrier_trans_grad_zero {z0 : Coord} {x : Coord × LowRankBellUnknown}
    (h : DifferentiableAt ℝ (lowRankBellExpandedBarrier z0) (0,x)) :
    fderiv ℝ (lowRankBellExpandedBarrier z0) (0,x) ∘L lowRankBellSystemInTrans = 0 := by
  rcases x with ⟨y,u,k,v⟩
  let L := lowRankBellSystemInTrans
  let f := fun w => ((0,y,u,k,v) : LowRankBellSystemInput) + L w
  have hf0 : f 0 = (0,y,u,k,v) := by simp [f]
  have hLf : HasFDerivAt (L : lowRankBellTransverse → LowRankBellSystemInput) L 0 :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := lowRankBellTransverse)
      (F := LowRankBellSystemInput) L
  have hf : HasFDerivAt f L 0 :=
    HasFDerivAt.const_add (𝕜 := ℝ) (E := lowRankBellTransverse)
      (F := LowRankBellSystemInput) (0,y,u,k,v) hLf
  have hd : HasFDerivAt (lowRankBellExpandedBarrier z0)
      (fderiv ℝ (lowRankBellExpandedBarrier z0) (0,y,u,k,v)) (f 0) := hf0.symm ▸ h.hasFDerivAt
  have hconst : lowRankBellExpandedBarrier z0 ∘ f = fun _ => lowRankBellExpandedBarrier z0 (0,y,u,k,v) := by
    funext w
    change lowRankBellExpandedBarrier z0 (0+0,y+0,u+0,k+0,v+w) = _
    simp only [add_zero]
    exact lowRankBell_expandedBarrier_zero_trans_constant z0 y u k _ _
  have he := (HasFDerivAt.comp (𝕜 := ℝ) (E := lowRankBellTransverse) (F := LowRankBellSystemInput)
      (G := ℝ) (0 : lowRankBellTransverse) hd hf).fderiv
  rw [hconst] at he
  change fderiv ℝ (Function.const lowRankBellTransverse (lowRankBellExpandedBarrier z0 (0,y,u,k,v)))
    (0 : lowRankBellTransverse) = _ at he
  rw [fderiv_const] at he
  exact he.symm

noncomputable def lowRankBellNormalizedResidual (z0 : Coord)
    (H : LowRankBellGradientParameter → Coord →L[ℝ] ℝ)
    (K : LowRankBellSystemInput → lowRankBellTransverse →L[ℝ] ℝ)
    (p : LowRankBellSystemInput) : LowRankBellSystemOutput :=
  let F := fderiv ℝ (lowRankBellExpandedBarrier z0) p
  let E := H (lowRankBellEntropyParameter z0 p)
  ((lowRank_bellEntropyGrad (lowRankBellChart z0 p.1 p.2.2)) lowRankBellRadialVector +
      F (0,0,1,0,0),
    E ∘L lowRankBellTanCLM + F ∘L lowRankBellSystemInTan,
    E ∘L lowRankBellTransCLM + K p)

theorem lowRankBell_normalized_residual_contDiffOn
    (z0 : Coord) {S : Set LowRankBellSystemInput} (hS : IsOpen S)
    (hB : ContDiffOn ℝ 3 (lowRankBellExpandedBarrier z0) S)
    {H : LowRankBellGradientParameter → Coord →L[ℝ] ℝ}
    (hH : ContDiffOn ℝ 1 H lowRankBellGradientDomain)
    (hdom : MapsTo (lowRankBellEntropyParameter z0) S lowRankBellGradientDomain)
    {K : LowRankBellSystemInput → lowRankBellTransverse →L[ℝ] ℝ}
    (hK : ContDiffOn ℝ 1 K S) :
    ContDiffOn ℝ 1 (lowRankBellNormalizedResidual z0 H K) S := by
  have hE := hH.comp (lowRankBell_entropyParameter_contDiff (n := 1) z0).contDiffOn hdom
  have hF : ContDiffOn ℝ 1 (fderiv ℝ (lowRankBellExpandedBarrier z0)) S :=
    hB.fderiv_of_isOpen hS (by norm_num)
  have hG : ContDiffOn ℝ 1 lowRank_bellEntropyGrad positivePauliDomain := by
    have hh : ContDiffOn ℝ 2 (entropyObjective lowRankBellInput) positivePauliDomain :=
      fun p hp => (lowRank_entropyObjective_analyticAt_positive _ hp).contDiffAt.contDiffWithinAt
    exact hh.fderiv_of_isOpen positivePauliDomain_open (by norm_num)
  have hChart : ContDiff ℝ 1 (fun p : LowRankBellSystemInput => lowRankBellChart z0 p.1 p.2.2) :=
    lowRankBell_regularQ_contDiff.comp (lowRankBell_expand_contDiff z0)
  have hGr : ContDiffOn ℝ 1 (fun p : LowRankBellSystemInput =>
      lowRank_bellEntropyGrad (lowRankBellChart z0 p.1 p.2.2) lowRankBellRadialVector) S :=
    (hG.comp hChart.contDiffOn (fun p hp => (hdom hp).2)).clm_apply contDiffOn_const
  have hU : ContDiffOn ℝ 1 (fun p => fderiv ℝ (lowRankBellExpandedBarrier z0) p
      (0,0,1,0,0)) S :=
    ContDiffOn.clm_apply (𝕜 := ℝ) (E := LowRankBellSystemInput) (F := LowRankBellSystemInput)
      (G := ℝ) hF (contDiffOn_const (c := ((0,0,1,0,0) : LowRankBellSystemInput)))
  have hT := ((ContinuousLinearMap.compL ℝ lowRankBellTangential Coord ℝ).contDiff.comp_contDiffOn
      hE).clm_apply (contDiffOn_const (c := lowRankBellTanCLM))
  have hTV := (((ContinuousLinearMap.compL ℝ lowRankBellTangential LowRankBellSystemInput ℝ).contDiff)
      |>.comp_contDiffOn hF).clm_apply (contDiffOn_const (c := lowRankBellSystemInTan))
  have hV := ((ContinuousLinearMap.compL ℝ lowRankBellTransverse Coord ℝ).contDiff.comp_contDiffOn
      hE).clm_apply (contDiffOn_const (c := lowRankBellTransCLM))
  exact (hGr.add hU).prodMk ((hT.add hTV).prodMk (hV.add hK))

#print axioms lowRankBell_expandedBarrier_trans_grad_zero
#print axioms lowRankBell_normalized_residual_contDiffOn
end Vienna08
