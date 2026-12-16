module
public import Vienna08.LowRankBellParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
open Filter Set MeasureTheory Metric
open scoped Topology Interval
namespace Vienna08
set_option maxHeartbeats 1100000

variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem lowRank_contDiffOn_intervalIntegral {S : Set X} (hS : IsOpen S) {F : X × ℝ → E}
    (hF : ContDiffOn ℝ 1 F (S ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ 1 (fun x => ∫ t in (0:ℝ)..1, F (x,t)) S := by
  let G := fderiv ℝ F
  let L := ContinuousLinearMap.inl ℝ X ℝ
  have hOpen : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
  have hG : ContinuousOn G (S ×ˢ (univ : Set ℝ)) :=
    (hF.fderiv_of_isOpen hOpen (m := 0) (by norm_num)).continuousOn
  apply lowRank_contDiffOn_intervalIntegral_of_continuous_param_deriv hS (F := Function.curry F) hF.continuousOn
    (G := fun x t => G (x,t) ∘L L)
  · exact (ContinuousLinearMap.compL ℝ X (X × ℝ) E).continuous.comp_continuousOn hG |>.clm_apply
      continuousOn_const
  · intro x hx t ht
    have hd := (hF.differentiableOn (by norm_num) (x,t) (show (x,t) ∈ S ×ˢ (univ : Set ℝ)
      from ⟨hx,mem_univ t⟩)).differentiableAt (hOpen.mem_nhds ⟨hx,mem_univ t⟩)
    exact hd.hasFDerivAt.comp x (hasFDerivAt_id x |>.prodMk (hasFDerivAt_const t x))

noncomputable def lowRank_clipUnit (t : ℝ) : ℝ := max 0 (min 1 t)

theorem lowRank_clipUnit_continuous : Continuous lowRank_clipUnit :=
  continuous_const.max (continuous_const.min continuous_id)

theorem lowRank_clipUnit_mem (t : ℝ) : lowRank_clipUnit t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem lowRank_clipUnit_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : lowRank_clipUnit t = t := by
  unfold lowRank_clipUnit
  rw [min_eq_right ht.2,max_eq_right ht.1]

/-- A parameter-dependent first-order subtraction has a C¹ divided difference
up to and across the zero parameter if the original function is C². -/
theorem lowRank_hadamard_C1 {S : Set (ℝ × Y)} (hS : IsOpen S)
    (hshape : ∀ p ∈ S, ∀ t ∈ Icc (0:ℝ) 1, (t*p.1,p.2) ∈ S)
    {F : ℝ × Y → E} (hF : ContDiffOn ℝ 2 F S) :
    ∃ H : ℝ × Y → E, ContDiffOn ℝ 1 H S ∧
      (∀ p ∈ S, p.1 • H p = F p - F (0,p.2)) ∧
      (∀ y, (0,y) ∈ S → H (0,y) = fderiv ℝ F (0,y) (1,0)) := by
  let C := fun r : (ℝ × Y) × ℝ => (lowRank_clipUnit r.2 * r.1.1,r.1.2)
  let J := fun q : ℝ × Y => fderiv ℝ F q (1,0)
  let H := fun p => ∫ t in (0:ℝ)..1, J (C (p,t))
  have hCmap : MapsTo C (S ×ˢ (univ : Set ℝ)) S := fun r hr =>
    hshape _ hr.1 _ (lowRank_clipUnit_mem r.2)
  have hJ : ContDiffOn ℝ 1 J S :=
    (hF.fderiv_of_isOpen hS (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffOn_const
  have hclip : ∀ t, lowRank_clipUnit t ∈ Icc (0:ℝ) 1 := lowRank_clipUnit_mem
  have hHcd : ContDiffOn ℝ 1 H S := by
    have hCc : Continuous C :=
      ((lowRank_clipUnit_continuous.comp continuous_snd).mul continuous_fst.fst).prodMk
        continuous_fst.snd
    let L := fun t : ℝ => lowRank_clipUnit t •
        ((ContinuousLinearMap.inl ℝ ℝ Y).comp (ContinuousLinearMap.fst ℝ ℝ Y)) +
      ((ContinuousLinearMap.inr ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ Y))
    let G := fun r : (ℝ × Y) × ℝ => fderiv ℝ J (C r) ∘L L r.2
    have hJd : ContinuousOn (fderiv ℝ J) S :=
      (hJ.fderiv_of_isOpen hS (m := 0) (by norm_num)).continuousOn
    have hL : Continuous L := (lowRank_clipUnit_continuous.smul continuous_const).add continuous_const
    apply lowRank_contDiffOn_intervalIntegral_of_continuous_param_deriv hS (F := Function.curry (J ∘ C))
      (hJ.continuousOn.comp hCc.continuousOn hCmap) (G := Function.curry G)
    · exact ((ContinuousLinearMap.compL ℝ (ℝ × Y) (ℝ × Y) E).continuous.comp_continuousOn
        (hJd.comp hCc.continuousOn hCmap)).clm_apply (hL.comp continuous_snd).continuousOn
    · intro p hp t ht
      have hCt : HasFDerivAt (fun x => C (x,t)) (L t) p := by
        convert (L t).hasFDerivAt using 1
        ext x
        all_goals simp [C,L,Prod.smul_mk,mul_comm]
        all_goals rfl
      have hc := hshape p hp _ (hclip t)
      exact ((hJ.differentiableOn (by norm_num) (C (p,t)) hc).differentiableAt
        (hS.mem_nhds hc)).hasFDerivAt.comp p hCt
  refine ⟨H,hHcd,?_,?_⟩
  · intro p hp
    have hs (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun x => F (x*p.1,p.2)) (p.1 • J (t*p.1,p.2)) t := by
      have hst := hshape p hp t (by simpa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using ht)
      have hd := ((hF.differentiableOn (by norm_num)) (t*p.1,p.2) hst).differentiableAt (hS.mem_nhds hst)
      have ht' : HasDerivAt (fun x => (x*p.1,p.2)) (p.1 • ((1,0) : ℝ × Y)) t := by
        have h := ((hasDerivAt_id t).mul_const p.1).hasFDerivAt.prodMk
          (hasDerivAt_const t p.2).hasFDerivAt
        simpa using h.hasDerivAt
      simpa only [J,Function.comp_def,map_smul] using hd.hasFDerivAt.comp_hasDerivAt t ht'
    have hcp : Continuous (fun t : ℝ => C (p,t)) := by
      change Continuous (fun t : ℝ => (lowRank_clipUnit t * p.1,p.2))
      exact (lowRank_clipUnit_continuous.mul continuous_const).prodMk continuous_const
    have hc : Continuous (fun t => J (C (p,t))) := hJ.continuousOn.comp_continuous hcp
      (fun t => hshape p hp _ (hclip t))
    have hi : IntervalIntegrable (fun t => p.1 • J (C (p,t))) volume 0 1 :=
      (continuous_const.smul hc).intervalIntegrable _ _
    have he : EqOn (fun t => p.1 • J (t*p.1,p.2)) (fun t => p.1 • J (C (p,t))) (uIcc 0 1) := by
      intro t ht
      dsimp [C]
      rw [lowRank_clipUnit_eq (by simpa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using ht)]
    have hi' := hi.congr (fun t ht => (he (uIoc_subset_uIcc ht)).symm)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hs hi'
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_smul] at hh
    simpa [H,one_mul,zero_mul] using hh
  · intro y hy
    have hC : (fun t : ℝ => C ((0,y),t)) = fun _ => (0,y) := by
      funext t
      simp [C]
    have hh : (fun t : ℝ => J (C ((0,y),t))) = fun _ => J (0,y) := by
      funext t
      rw [congrFun hC t]
    change (∫ t in (0:ℝ)..1, J (C ((0,y),t))) = J (0,y)
    rw [hh]
    simp

#print axioms lowRank_hadamard_C1
end Vienna08
