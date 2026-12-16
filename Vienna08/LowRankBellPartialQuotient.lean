module
public import Vienna08.LowRankBellHadamard

@[expose] public section
open Filter Set
open scoped Topology
namespace Vienna08
set_option maxHeartbeats 750000

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem lowRank_div_partial_fderiv {S : Set (ℝ × X)} (hS : IsOpen S)
    (hshape : ∀ p ∈ S, ∀ t ∈ Icc (0:ℝ) 1, (t*p.1,p.2) ∈ S)
    {B : ℝ × X → ℝ} (hB : ContDiffOn ℝ 3 B S)
    (L : V →L[ℝ] ℝ × X)
    (hzero : ∀ x, (0,x) ∈ S → fderiv ℝ B (0,x) ∘L L = 0) :
    ∃ K : ℝ × X → V →L[ℝ] ℝ, ContDiffOn ℝ 1 K S ∧
      (∀ p ∈ S, p.1 • K p = fderiv ℝ B p ∘L L) ∧
      (∀ x, (0,x) ∈ S → K (0,x) =
        fderiv ℝ (fun p => fderiv ℝ B p ∘L L) (0,x) (1,0)) := by
  let F := fun p => fderiv ℝ B p ∘L L
  have hd : ContDiffOn ℝ 2 (fderiv ℝ B) S := hB.fderiv_of_isOpen hS (by norm_num)
  have hF : ContDiffOn ℝ 2 F S :=
    ((ContinuousLinearMap.compL ℝ V (ℝ × X) ℝ).contDiff.comp_contDiffOn hd).clm_apply contDiffOn_const
  obtain ⟨K,hK,hKq,hKz⟩ := lowRank_hadamard_C1 hS hshape hF
  refine ⟨K,hK,?_,hKz⟩
  intro p hp
  have hz : (0,p.2) ∈ S := by simpa using hshape p hp 0 (by norm_num)
  have hh := hKq p hp
  change p.1 • K p = _ - (fderiv ℝ B (0,p.2) ∘L L) at hh
  rwa [hzero _ hz,sub_zero] at hh

#print axioms lowRank_div_partial_fderiv
end Vienna08
