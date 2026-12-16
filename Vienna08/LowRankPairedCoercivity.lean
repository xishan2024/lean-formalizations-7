module
public import Vienna08.LowRankResolventSpan
public import Vienna08.TiltedFullRankTail

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped Topology ComplexOrder

namespace Vienna08

noncomputable def lowRankResolvent (q : Coord) (u : ℝ) : Operator :=
  (logSegment (affineState pauliBasis q) u)⁻¹

noncomputable def lowRankPairedKernel (ρ : Operator) (z : (Coord × Coord) × ℝ) : ℝ :=
  entropyCurvatureKernel ρ z +
    entropyCurvatureKernel ρ (z.1, z.2 + 1/4)

theorem lowRankPairedKernel_uniform {ρ : Operator} (hρ : ρ.PosSemidef)
    {K : Set Coord} (hK : IsCompact K) (hPPT : K ⊆ pptPauliDomain)
    (hspan : ∀ q ∈ K, ∀ u ∈ Icc (1/4 : ℝ) (3/8),
      3 ≤ (Matrix.fromCols (lowRankResolvent q u * ρ)
        (lowRankResolvent q (u+1/4) * ρ)).rank) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ K, ∀ v : Coord, ‖v‖ = 1 →
      ∀ u ∈ Icc (1/4 : ℝ) (3/8), c ≤ lowRankPairedKernel ρ ((q,v),u) := by
  let L := (K ×ˢ Metric.sphere (0 : Coord) 1) ×ˢ Icc (1/4 : ℝ) (3/8)
  have hL : IsCompact L := (hK.prod (isCompact_sphere _ _)).prod isCompact_Icc
  have hp (z : (Coord × Coord) × ℝ) (hz : z ∈ L)
      (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s < 1) :
      (logSegment (affineState pauliBasis z.1.1) s).PosDef :=
    logSegment_posDef_psd (positiveSemidefinite_iff_matrix.mp (hPPT hz.1.1).1.1) h₀ h₁
  have hc : ContinuousOn (lowRankPairedKernel ρ) L := by
    rintro ⟨⟨q,v⟩,u⟩ hz
    have h₁ : ContinuousAt (entropyCurvatureKernel ρ) ((q,v),u) := continuousAt_entropyCurvatureKernel ρ
      (hp ((q,v),u) hz u (by linarith [hz.2.1]) (by linarith [hz.2.2])).isUnit
    have h₂ : ContinuousAt (entropyCurvatureKernel ρ) ((q,v),u+1/4) :=
      continuousAt_entropyCurvatureKernel ρ
      (hp ((q,v),u) hz (u+1/4) (by linarith [hz.2.1]) (by linarith [hz.2.2])).isUnit
    have hA : Continuous (fun x : (Coord × Coord) × ℝ => (x.1,x.2+1/4)) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    exact (h₁.add (h₂.comp (f := fun x => (x.1,x.2+1/4)) hA.continuousAt)).continuousWithinAt
  by_cases he : L.Nonempty
  · obtain ⟨⟨⟨q,v⟩,u⟩,hz,hm⟩ := hL.exists_isMinOn he hc
    refine ⟨lowRankPairedKernel ρ ((q,v),u), ?_, ?_⟩
    · have hv : v ≠ 0 := by
        have hn : ‖v‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hz.1.2
        intro h
        simp [h] at hn
      let V := chartDirection pauliBasis v
      let R := lowRankResolvent q u
      let S := lowRankResolvent q (u+1/4)
      have hR : R.PosDef := (hp ((q,v),u) hz u (by linarith [hz.2.1]) (by linarith [hz.2.2])).inv
      have hS : S.PosDef :=
        (hp ((q,v),u) hz (u+1/4) (by linarith [hz.2.1]) (by linarith [hz.2.2])).inv
      have hvH : V.IsHermitian := chartDirection_isHermitian _
      have h := trace_two_resolventEnergies_pos hρ hR hS (hspan q hz.1.1 u hz.2)
        hvH (chartDirection_trace_zero _) (chartDirection_ne_zero hv)
      have hR0 := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hρ
        (resolventHessian_psd hR.posSemidef hvH))).1
      have hS0 := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hρ
        (resolventHessian_psd hS.posSemidef hvH))).1
      change 0 < (2*u) * (ρ*(R*V*R*V*R)).trace.re +
            (2*(u+1/4)) * (ρ*(S*V*S*V*S)).trace.re
      have hu : 0 < u := by linarith [hz.2.1]
      nlinarith only [h,hR0,hS0,mul_pos (show 0 < 2*u by positivity) h]
    · intro q' hq' v' hv' u' hu'
      exact hm (show ((q',v'),u') ∈ L from ⟨⟨hq',by simpa [Metric.mem_sphere,dist_zero_right] using hv'⟩,hu'⟩)
  · refine ⟨1,zero_lt_one,?_⟩
    intro q hq v hv u hu
    exact (he ⟨((q,v),u),⟨⟨hq,by simpa [Metric.mem_sphere,dist_zero_right] using hv⟩,hu⟩⟩).elim


end Vienna08
