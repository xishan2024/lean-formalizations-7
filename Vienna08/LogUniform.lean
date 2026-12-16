module

public import Vienna08.LogDerivative
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Topology.Order.Compact

@[expose] public section

open scoped ComplexOrder Matrix.Norms.Operator
open Set Filter Matrix
open scoped Topology

namespace Vienna08

noncomputable def logSegmentLine (A V : Operator) (p : ℝ × ℝ) : Operator :=
  logSegment (A + p.1 • V) p.2

theorem continuous_logSegmentLine (A V : Operator) : Continuous (logSegmentLine A V) := by
  unfold logSegmentLine logSegment
  exact ((continuous_const.sub continuous_snd).smul continuous_const).add
    (continuous_snd.smul (continuous_const.add (continuous_fst.smul continuous_const)))

theorem logSegmentLine_uniform_unit {A : Operator} (hA : A.PosDef) (V : Operator) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : ℝ) δ, ∀ u ∈ Icc (0 : ℝ) 1,
      IsUnit (logSegmentLine A V (x,u)) := by
  let U : Set (ℝ × ℝ) := {p | (logSegmentLine A V p).det ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (continuous_logSegmentLine A V).matrix_det continuous_const
  have hsub : ({(0 : ℝ)} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ U := by
    rintro ⟨x,u⟩ ⟨hx, hu⟩
    have hx' : x = 0 := mem_singleton_iff.mp hx
    subst x
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (logSegment_isUnit hA hu)
    exact (show IsUnit (logSegmentLine A V (0,u)).det from
      by simpa only [logSegmentLine, zero_smul, add_zero] using hdet).ne_zero
  obtain ⟨S,T,hS,_,h0,hT,hST⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU hsub
  have hz : (0 : ℝ) ∈ S := h0 (mem_singleton _)
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hS 0 hz
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro x hx u hu
  have hp : (x,u) ∈ U :=
    hST ⟨hb (Metric.closedBall_subset_ball (half_lt_self hε) hx), hT hu⟩
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp)

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_logIntegrand_at (A V : Operator) (x u : ℝ)
    (h : IsUnit (logSegmentLine A V (x,u))) :
    HasDerivAt (fun t : ℝ => logIntegrand (A + t • V) u)
      ((logSegmentLine A V (x,u))⁻¹ * V * (logSegmentLine A V (x,u))⁻¹) x := by
  have h₀ := hasDerivAt_logIntegrand_line (A + x • V) V h
  let F : ℝ → Operator := fun t => logIntegrand (A + x • V + t • V) u
  have ht : HasDerivAt (fun s : ℝ => s - x) 1 x := by
    simpa only [id_eq] using (hasDerivAt_id x).sub_const x
  have hzero : x - x = 0 := sub_self x
  change HasDerivAt F _ 0 at h₀
  have h₀' : HasDerivAt F _ (x - x) := hzero.symm ▸ h₀
  have hc := HasDerivAt.scomp (h := fun s : ℝ => s - x) x h₀' ht
  have he : (F ∘ fun t : ℝ => t - x) = fun t : ℝ => logIntegrand (A + t • V) u := by
    funext t
    change logIntegrand (A + x • V + (t - x) • V) u = _
    rw [add_assoc, ← add_smul, show x + (t - x) = t by ring]
  rw [← he]
  rw [one_smul] at hc
  exact hc

end Vienna08
