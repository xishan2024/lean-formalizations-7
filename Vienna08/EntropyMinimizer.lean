module

public import Vienna08.EntropyBoundary

@[expose] public section

open Set Filter Matrix
open scoped Topology ComplexOrder

namespace Vienna08

def positivePauliDomain : Set Coord := {q | positiveDefinite (affineState pauliBasis q)}

theorem positivePauliDomain_open : IsOpen positivePauliDomain :=
  isOpen_positiveDefinite_family _ (continuous_affineState_entry pauliBasis) affinePauli_hermitian

theorem positivePauliDomain_convex : Convex ℝ positivePauliDomain := by
  intro q hq r hr a b ha hb hab
  have he : a • q + b • r = coordinateSegment q r b := by
    rw [coordinateSegment, show 1 - b = a by linarith]
  change positiveDefinite (affineState pauliBasis (a • q + b • r))
  rw [he, affineState_coordinateSegment]
  have hlin : affineState pauliBasis q + b • (affineState pauliBasis r - affineState pauliBasis q) =
      a • affineState pauliBasis q + b • affineState pauliBasis r := by
    have hh : a = 1 - b := by linarith
    rw [hh, smul_sub, sub_smul, one_smul]
    abel
  rw [hlin]
  have hq' : (affineState pauliBasis q).PosDef := positiveDefinite_iff_matrix.mp hq
  have hr' : (affineState pauliBasis r).PosDef := positiveDefinite_iff_matrix.mp hr
  apply positiveDefinite_iff_matrix.mpr
  by_cases ha' : 0 < a
  · exact (hq'.smul ha').add_posSemidef (hr'.posSemidef.smul hb)
  · rw [add_comm]
    exact (hr'.smul (by linarith)).add_posSemidef (hq'.posSemidef.smul ha)

theorem pptPauliDomain_convex : Convex ℝ pptPauliDomain := by
  rw [← closure_strictPauliDomain]
  exact (strictDomain_convex pauliBasis).closure

theorem entropy_finite_implies_positive {ρ : Operator} (hρ : ρ.PosDef)
    {q : Coord} (hq : q ∈ pptPauliDomain) (hf : extendedEntropyObjective ρ q ≠ ⊤) :
    q ∈ positivePauliDomain := by
  have hPPT : isPPT (affineState pauliBasis q) := hq
  have hA := positiveSemidefinite_iff_matrix.mp hPPT.1.1
  have hp : ∀ i, 0 < hA.isHermitian.eigenvalues i := by
    intro i
    by_contra! hi
    have he := le_antisymm hi (hA.eigenvalues_nonneg i)
    exact hf (extendedEntropy_top_of_zeroEigenvalue hρ hPPT.1 hA.isHermitian he)
  exact positiveDefinite_iff_matrix.mpr (hA.isHermitian.posDef_iff_eigenvalues_pos.mpr hp)

theorem exists_unique_entropy_minimizer {ρ : Operator} (hρ : ρ.PosDef) :
    ∃! q : Coord, q ∈ pptPauliDomain ∧
      IsMinOn (extendedEntropyObjective ρ) pptPauliDomain q := by
  have hsub : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  have h0 := hsub (strictDomain_zero pauliBasis)
  have hf0 : extendedEntropyObjective ρ 0 < ⊤ := by
    rw [extendedEntropyObjective_strict hρ.posSemidef (strictDomain_zero pauliBasis).1]
    exact EReal.coe_lt_top _
  obtain ⟨q,hq,hmin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn ⟨0,h0⟩ pptPauliDomain_compact
      ((lowerSemicontinuous_extendedEntropyObjective ρ).lowerSemicontinuousOn pptPauliDomain)
  refine ⟨q,⟨hq,hmin⟩,?_⟩
  intro r hr
  have hpos {x : Coord} (hx : x ∈ pptPauliDomain)
      (hm : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain x) :
      x ∈ positivePauliDomain :=
    entropy_finite_implies_positive hρ hx ((hm h0).trans_lt hf0).ne
  have hq' := hpos hq hmin
  have hr' := hpos hr.1 hr.2
  have hs := entropyObjective_strictConvexOn_of_positive hρ positivePauliDomain_open
    positivePauliDomain_convex (fun _ h => h)
  by_contra hne
  let m := (1 / 2 : ℝ) • r + (1 / 2 : ℝ) • q
  have hm : m ∈ pptPauliDomain := pptPauliDomain_convex hr.1 hq
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hm' : m ∈ positivePauliDomain := positivePauliDomain_convex hr' hq'
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hlt := hs.2 hr' hq' hne (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)
  have hle : entropyObjective ρ q ≤ entropyObjective ρ m := by
    have hp : extendedEntropyObjective ρ q ≤ extendedEntropyObjective ρ m := hmin hm
    rw [extendedEntropyObjective_strict hρ.posSemidef hq',
      extendedEntropyObjective_strict hρ.posSemidef hm'] at hp
    exact EReal.coe_le_coe_iff.mp hp
  have heq : entropyObjective ρ r = entropyObjective ρ q := by
    apply EReal.coe_eq_coe_iff.mp
    rw [← extendedEntropyObjective_strict hρ.posSemidef hr',
      ← extendedEntropyObjective_strict hρ.posSemidef hq']
    exact le_antisymm (hr.2 hq) (hmin hr.1)
  change entropyObjective ρ m <
    (1 / 2 : ℝ) * entropyObjective ρ r + (1 / 2 : ℝ) * entropyObjective ρ q at hlt
  linarith

theorem entropy_strictDomain_near_minimum {ρ : Operator} {x : Coord}
    (hx : x ∈ pptPauliDomain) (hxp : x ∈ positivePauliDomain) :
    ∀ a > entropyObjective ρ x, ∃ y ∈ strictDomain pauliBasis, entropyObjective ρ y < a := by
  intro a ha
  have hC := (entropyObjective_continuousOn_of_positive ρ
      (D := positivePauliDomain) (fun _ h => h)).continuousWithinAt hxp
  have ht := hC.continuousAt (positivePauliDomain_open.mem_nhds hxp)
  have hN : {y | entropyObjective ρ y < a} ∈ 𝓝 x :=
    ht.tendsto.eventually (eventually_lt_nhds ha)
  rw [← closure_strictPauliDomain] at hx
  obtain ⟨y, hya⟩ := mem_closure_iff_nhds'.mp hx _ hN
  exact ⟨y, y.property, hya⟩

theorem tendsto_entropy_central_path {ρ : Operator} (hρ : ρ.PosDef) (q : ℝ → Coord)
    (hcentral : ∀ ε > 0, q ε ∈ strictDomain pauliBasis ∧
      IsMinOn (barrierObjective (entropyObjective ρ) ε) (strictDomain pauliBasis) (q ε)) :
    ∃ x ∈ pptPauliDomain, IsMinOn (extendedEntropyObjective ρ) pptPauliDomain x ∧
      Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  obtain ⟨x,⟨hx,hxmin⟩,hunique⟩ := exists_unique_entropy_minimizer hρ
  have hsub : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  have h0 := hsub (strictDomain_zero pauliBasis)
  have hf0 : extendedEntropyObjective ρ 0 < ⊤ := by
    rw [extendedEntropyObjective_strict hρ.posSemidef (strictDomain_zero pauliBasis).1]
    exact EReal.coe_lt_top _
  have hxp := entropy_finite_implies_positive hρ hx ((hxmin h0).trans_lt hf0).ne
  have hlow {y : Coord} (hy : y ∈ strictDomain pauliBasis) :
      entropyObjective ρ x ≤ entropyObjective ρ y := by
    have h : extendedEntropyObjective ρ x ≤ extendedEntropyObjective ρ y := hxmin (hsub hy)
    rw [extendedEntropyObjective_strict hρ.posSemidef hxp,
      extendedEntropyObjective_strict hρ.posSemidef hy.1] at h
    exact EReal.coe_le_coe_iff.mp h
  let L := 𝓝[>] (0 : ℝ)
  have hpos : ∀ᶠ ε : ℝ in L, 0 < ε := self_mem_nhdsWithin
  have hmem : ∀ᶠ ε in L, q ε ∈ pptPauliDomain :=
    hpos.mono fun ε hε => hsub (hcentral ε hε).1
  have hv := tendsto_central_values q (fun _ h => hlow h)
    (entropy_strictDomain_near_minimum (ρ := ρ) hx hxp) hcentral
  have heq : (fun ε => (entropyObjective ρ (q ε) : EReal)) =ᶠ[L]
      extendedEntropyObjective ρ ∘ q :=
    hpos.mono fun ε hε => (extendedEntropyObjective_strict hρ.posSemidef (hcentral ε hε).1.1).symm
  have hv' : Tendsto (extendedEntropyObjective ρ ∘ q) L (𝓝 (extendedEntropyObjective ρ x)) := by
    rw [extendedEntropyObjective_strict hρ.posSemidef hxp]
    exact (continuous_coe_real_ereal.continuousAt.tendsto.comp hv).congr' heq
  refine ⟨x,hx,hxmin,pptPauliDomain_compact.tendsto_nhds_of_unique_mapClusterPt hmem ?_⟩
  intro y hy hcl
  have hyv := mapClusterPt_min_of_objective_tendsto
    ((lowerSemicontinuous_extendedEntropyObjective ρ).lowerSemicontinuousOn pptPauliDomain)
    hy hmem hv' hcl
  exact hunique y ⟨hy, fun z hz => hyv.trans (hxmin hz)⟩

end Vienna08
