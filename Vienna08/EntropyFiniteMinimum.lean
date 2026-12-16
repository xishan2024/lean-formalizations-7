module

public import Vienna08.EntropyDepolarization
public import Vienna08.EntropyTiltedPath

@[expose] public section

open Set Filter Matrix
open scoped Topology ComplexOrder

namespace Vienna08

theorem exists_finite_ppt_entropy_minimum {ρ : Operator} (hρ : ρ.PosSemidef) :
    ∃ x ∈ pptPauliDomain, ∃ L : ℝ,
      extendedEntropyObjective ρ x = (L : EReal) ∧
      IsMinOn (extendedEntropyObjective ρ) pptPauliDomain x := by
  have hsub : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  have h0 := hsub (strictDomain_zero pauliBasis)
  obtain ⟨x, hx, hm⟩ :=
    LowerSemicontinuousOn.exists_isMinOn ⟨0, h0⟩ pptPauliDomain_compact
      ((lowerSemicontinuous_extendedEntropyObjective ρ).lowerSemicontinuousOn pptPauliDomain)
  have h0' : extendedEntropyObjective ρ 0 < ⊤ := by
    rw [extendedEntropyObjective_strict hρ (strictDomain_zero pauliBasis).1]
    exact EReal.coe_lt_top _
  have htop : extendedEntropyObjective ρ x ≠ ⊤ := ((hm h0).trans_lt h0').ne
  have hbot : extendedEntropyObjective ρ x ≠ ⊥ := by
    have hle : (clippedEntropyObjective ρ 0 x : EReal) ≤ extendedEntropyObjective ρ x :=
      le_iSup (fun n : ℕ => (clippedEntropyObjective ρ n x : EReal)) 0
    exact ((EReal.bot_lt_coe _).trans_le hle).ne'
  refine ⟨x, hx, (extendedEntropyObjective ρ x).toReal, ?_, hm⟩
  exact (EReal.coe_toReal htop hbot).symm

theorem tendsto_tilted_entropy_ppt_minimum {ρ : Operator} (hρ : ρ.PosSemidef)
    (y : Coord) (q : ℝ → Coord)
    (hmin : ∀ t > 0, q t ∈ strictDomain pauliBasis ∧
      IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) (q t)) :
    ∃ x ∈ pptPauliDomain, ∃ L : ℝ,
      extendedEntropyObjective ρ x = (L : EReal) ∧
      IsMinOn (extendedEntropyObjective ρ) pptPauliDomain x ∧
      Tendsto (fun t => entropyObjective ρ (q t)) atTop (𝓝 L) := by
  obtain ⟨x, hx, L, hv, hm⟩ := exists_finite_ppt_entropy_minimum hρ
  have hsub : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  have hlow (z : Coord) (hz : z ∈ strictDomain pauliBasis) : L ≤ entropyObjective ρ z := by
    have hle : extendedEntropyObjective ρ x ≤ extendedEntropyObjective ρ z := hm (hsub hz)
    rw [hv, extendedEntropyObjective_strict hρ hz.1] at hle
    exact EReal.coe_le_coe_iff.mp hle
  exact ⟨x, hx, L, hv, hm, tendsto_tilted_values y q hlow
    (fun _ hu => strict_approximant_of_finite_extended hρ hx hv hu) hmin⟩

theorem tilted_cluster_minimizes_ppt_entropy {ρ : Operator} (hρ : ρ.PosSemidef)
    (y : Coord) (q : ℝ → Coord)
    (hmin : ∀ t > 0, q t ∈ strictDomain pauliBasis ∧
      IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) (q t))
    {z : Coord} (hz : z ∈ pptPauliDomain) (hCl : MapClusterPt z atTop q) :
    IsMinOn (extendedEntropyObjective ρ) pptPauliDomain z := by
  obtain ⟨x, hx, L, hv, hm⟩ := exists_finite_ppt_entropy_minimum hρ
  have hlow (w : Coord) (hw : w ∈ pptPauliDomain) : (L : EReal) ≤ extendedEntropyObjective ρ w := by
    rw [← hv]
    exact hm hw
  exact tilted_cluster_minimizes hρ y q hlow
    (fun _ hu => strict_approximant_of_finite_extended hρ hx hv hu) hmin hz hCl

theorem exists_ppt_entropy_minimizing_tilted_cluster {ρ : Operator} (hρ : ρ.PosSemidef)
    (y : Coord) :
    ∃ q : ℝ → Coord,
      (∀ t > 0, q t ∈ strictDomain pauliBasis ∧
        IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) (q t)) ∧
      ∃ z ∈ pptPauliDomain, MapClusterPt z atTop q ∧
        IsMinOn (extendedEntropyObjective ρ) pptPauliDomain z := by
  classical
  have hex : ∀ t : ℝ, ∃ z : Coord, 0 < t → z ∈ strictDomain pauliBasis ∧
      IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) z := by
    intro t
    by_cases ht : 0 < t
    · obtain ⟨z, hz, hm⟩ := exists_min_tiltedObjective hρ ht.le y
      exact ⟨z, fun _ => ⟨hz, hm⟩⟩
    · exact ⟨0, fun hp => (ht hp).elim⟩
  choose q hq using hex
  have hsub : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  have hmem : ∀ᶠ t : ℝ in atTop, q t ∈ pptPauliDomain :=
    (eventually_gt_atTop 0).mono fun t ht => hsub (hq t ht).1
  obtain ⟨z, hz, hc⟩ := pptPauliDomain_compact.exists_mapClusterPt_of_frequently hmem.frequently
  exact ⟨q, hq, z, hz, hc, tilted_cluster_minimizes_ppt_entropy hρ y q hq hz hc⟩

end Vienna08
