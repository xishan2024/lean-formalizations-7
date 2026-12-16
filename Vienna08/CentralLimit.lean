module

public import Vienna08.CentralMinimum

@[expose] public section

open Set Filter
open scoped Topology

namespace Vienna08

theorem determinantProduct_upper :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ strictDomain pauliBasis, determinantProduct q ≤ M := by
  have hsub : strictDomain pauliBasis ⊆ pptPauliDomain := by
    rw [← closure_strictPauliDomain]
    exact subset_closure
  have hzero := hsub (strictDomain_zero pauliBasis)
  obtain ⟨x, _, hx⟩ := pptPauliDomain_compact.exists_isMaxOn ⟨0, hzero⟩
    continuous_determinantProduct.continuousOn
  exact ⟨determinantProduct x, (determinantProduct_pos (strictDomain_zero pauliBasis)).trans_le
    (hx hzero), fun q hq => hx (hsub hq)⟩

theorem central_value_le {f : Coord → ℝ} {ε M : ℝ} (hε : 0 ≤ ε)
    {q y : Coord} (hq : q ∈ strictDomain pauliBasis) (hy : y ∈ strictDomain pauliBasis)
    (hmin : IsMinOn (barrierObjective f ε) (strictDomain pauliBasis) q)
    (hM : determinantProduct q ≤ M) :
    f q ≤ f y + ε * (Real.log M - Real.log (determinantProduct y)) := by
  have hm : barrierObjective f ε q ≤ barrierObjective f ε y := hmin hy
  unfold barrierObjective at hm
  have hlog := (Real.log_le_log_iff (determinantProduct_pos hq)
    ((determinantProduct_pos hq).trans_le hM)).mpr hM
  have hm' := mul_le_mul_of_nonneg_left hlog hε
  linarith

theorem tendsto_central_values {f : Coord → ℝ} {L : ℝ} (q : ℝ → Coord)
    (hlow : ∀ y ∈ strictDomain pauliBasis, L ≤ f y)
    (hnear : ∀ u > L, ∃ y ∈ strictDomain pauliBasis, f y < u)
    (hmin : ∀ ε > 0, q ε ∈ strictDomain pauliBasis ∧
      IsMinOn (barrierObjective f ε) (strictDomain pauliBasis) (q ε)) :
    Tendsto (fun ε => f (q ε)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨M, _, hM⟩ := determinantProduct_upper
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hpos] with ε hε
    exact ha.trans_le (hlow (q ε) (hmin ε hε).1)
  · intro a ha
    obtain ⟨y, hy, hyL⟩ := hnear a ha
    let C := Real.log M - Real.log (determinantProduct y)
    have ht : Tendsto (fun ε : ℝ => f y + ε * C) (𝓝[>] (0 : ℝ)) (𝓝 (f y)) := by
      have hc : Continuous (fun ε : ℝ => f y + ε * C) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
      simpa using h
    filter_upwards [hpos, ht.eventually (eventually_lt_nhds hyL)] with ε hε he
    have hq := hmin ε hε
    exact (central_value_le hε.le hq.1 hy hq.2 (hM (q ε) hq.1)).trans_lt he

end Vienna08
