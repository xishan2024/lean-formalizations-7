module

public import Vienna08.CentralLimit
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

open Set Filter
open scoped Topology

namespace Vienna08

theorem mapClusterPt_min_of_objective_tendsto {X Y R : Type*} [TopologicalSpace X]
    [LinearOrder R] [DenselyOrdered R] [TopologicalSpace R] [OrderTopology R]
    {S : Set X} {f : X → R} {F : Filter Y} {q : Y → X} {x : X} {L : R}
    (hf : LowerSemicontinuousOn f S) (hx : x ∈ S)
    (hmem : ∀ᶠ t in F, q t ∈ S) (hval : Tendsto (f ∘ q) F (𝓝 L))
    (hc : MapClusterPt x F q) : f x ≤ L := by
  by_contra! hxL
  obtain ⟨c,hLc,hcx⟩ := exists_between hxL
  obtain ⟨V,hV,heq⟩ := (lowerSemicontinuousOn_iff_preimage_Iic.mp hf) c
  have hxV : x ∉ V := by
    intro hv
    have hs : x ∈ S ∩ f ⁻¹' Iic c := heq.symm ▸ (show x ∈ S ∩ V from ⟨hx,hv⟩)
    exact (not_le_of_gt hcx) hs.2
  have hFreq : ∃ᶠ t in F, q t ∈ Vᶜ :=
    hc.frequently (hV.isOpen_compl.mem_nhds hxV)
  have hevent : ∀ᶠ t in F, q t ∈ V := by
    filter_upwards [hmem, hval.eventually (eventually_lt_nhds hLc)] with t ht hft
    have hp : q t ∈ S ∩ f ⁻¹' Iic c := ⟨ht, le_of_lt hft⟩
    exact (heq ▸ hp).2
  exact hFreq (hevent.mono fun t ht htc => htc ht)

theorem tendsto_central_minimizers {f : Coord → ℝ} {L : ℝ} {x : Coord}
    (q : ℝ → Coord)
    (hf : LowerSemicontinuousOn f pptPauliDomain)
    (hunique : ∀ y ∈ pptPauliDomain, f y ≤ L → y = x)
    (hlow : ∀ y ∈ strictDomain pauliBasis, L ≤ f y)
    (hnear : ∀ u > L, ∃ y ∈ strictDomain pauliBasis, f y < u)
    (hmin : ∀ ε > 0, q ε ∈ strictDomain pauliBasis ∧
      IsMinOn (barrierObjective f ε) (strictDomain pauliBasis) (q ε)) :
    Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have hsub : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), q ε ∈ pptPauliDomain :=
    hpos.mono fun ε hε => hsub (hmin ε hε).1
  apply pptPauliDomain_compact.tendsto_nhds_of_unique_mapClusterPt hmem
  intro y hy hCl
  exact hunique y hy (mapClusterPt_min_of_objective_tendsto hf hy hmem
    (tendsto_central_values q hlow hnear hmin) hCl)

end Vienna08
