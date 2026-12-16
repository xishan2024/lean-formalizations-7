module
public import Vienna08.AffineEnvelope
@[expose] public section
open Set Filter
open scoped Topology
namespace Vienna08
set_option maxHeartbeats 1000000

/-- A relative bound on the slope suffices for continuity of minimizers of
an affine objective on the finite-value stratum of a compact feasible set. -/
theorem affineOptimizer_tendsto {α : Type*} [TopologicalSpace α] {D P : Set α}
    (hD : IsCompact D) (hPD : P ⊆ D)
    {f : α → EReal} (hf : LowerSemicontinuousOn f D)
    (a b : α → ℝ) (t₀ δ : ℝ) (hδ : 0 < δ)
    (hform : ∀ x ∈ P, f x = (a x : EReal))
    (hbound : ∀ x ∈ P, δ*|b x| ≤ a x)
    (z : ℝ → α) (hz₀ : z t₀ ∈ P)
    (hmin : IsMinOn f D (z t₀))
    (huniq : ∀ y ∈ D, f y ≤ f (z t₀) → y = z t₀)
    (hz : ∀ᶠ t in 𝓝 t₀, z t ∈ P ∧
      IsMinOn (fun w => a w+(t-t₀)*b w) P (z t)) :
    Tendsto z (𝓝 t₀) (𝓝 (z t₀)) := by
  let U := fun t : ℝ => (a (z t₀)+(t-t₀)*b (z t₀))/(1-|t-t₀|/δ)
  have hU : Tendsto U (𝓝 t₀) (𝓝 (a (z t₀))) := by
    have hc : ContinuousAt U t₀ := by
      dsimp [U]
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · norm_num
    simpa [U] using hc.tendsto
  have hbelow : ∀ᶠ t in 𝓝 t₀, (fun _ : ℝ => a (z t₀)) t ≤ a (z t) := by
    filter_upwards [hz] with t ht
    have hh : f (z t₀) ≤ f (z t) := hmin (hPD ht.1)
    rw [hform _ hz₀, hform _ ht.1] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have habove : ∀ᶠ t in 𝓝 t₀, a (z t) ≤ U t := by
    have hv : Tendsto (fun t : ℝ => |t-t₀|) (𝓝 t₀) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => |t-t₀|) t₀ := by fun_prop
      simpa using hc.tendsto
    filter_upwards [hz,hv.eventually (eventually_lt_nhds hδ)] with t ht hnear
    have hnear' : 0 < 1-|t-t₀|/δ := sub_pos.mpr ((div_lt_one hδ).mpr hnear)
    have hg : a (z t)+(t-t₀)*b (z t) ≤ a (z t₀)+(t-t₀)*b (z t₀) := ht.2 hz₀
    have hb : |b (z t)| ≤ a (z t)/δ := (le_div_iff₀ hδ).mpr
      (by simpa [mul_comm] using hbound _ ht.1)
    have ha := mul_le_mul_of_nonneg_left hb (abs_nonneg (t-t₀))
    have hneg : -( (t-t₀)*b (z t)) ≤ |t-t₀| * |b (z t)| := by
      rw [← abs_mul]
      exact neg_le_abs _
    dsimp [U]
    apply (le_div_iff₀ hnear').mpr
    calc
      _ = a (z t)-|t-t₀| *(a (z t)/δ) := by ring
      _ ≤ a (z t)+(t-t₀)*b (z t) := by linarith
      _ ≤ _ := hg
  have hva : Tendsto (a ∘ z) (𝓝 t₀) (𝓝 (a (z t₀))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU hbelow habove
  have hvf : Tendsto (f ∘ z) (𝓝 t₀) (𝓝 (f (z t₀))) := by
    rw [hform _ hz₀]
    apply (continuous_coe_real_ereal.continuousAt.tendsto.comp hva).congr'
    exact hz.mono fun t ht => (hform _ ht.1).symm
  have hmem : ∀ᶠ t in 𝓝 t₀, z t ∈ D := hz.mono fun _ ht => hPD ht.1
  refine hD.tendsto_nhds_of_unique_mapClusterPt hmem ?_
  intro y hy hcl
  exact huniq y hy (mapClusterPt_min_of_objective_tendsto hf hy hmem hvf hcl)

theorem affineSlopeBound_of_nonneg {a b δ : ℝ} (hminus : 0 ≤ a-δ*b)
    (hplus : 0 ≤ a+δ*b) : δ*|b| ≤ a := by
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

end Vienna08
