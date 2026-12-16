module
public import Vienna08.SimpleCoverMixedStep
public import Vienna08.ClosedLiouvillianAppend
public import Vienna08.SimpleTowerAmbient

@[expose] public section
open Differential
namespace Vienna08

variable {E : Type*} [Field E] [CharZero E] [Algebra ℂ E]

/-- A finite primitive/exponential continuation is also an allowed
continuation of a mixed tower. -/
theorem ClosedMixedReach.append_closedLiouvillian
    {D : Derivation ℤ E E} {F₀ F G : IntermediateField ℂ E}
    (h : ClosedMixedReach D F₀ F) (h' : ClosedLiouvillianReach D F G) :
    ClosedMixedReach D F₀ G := by
  induction h' with
  | base _ _ => exact h
  | step _ hFG stable closed edge ih => exact .elementary ih hFG stable closed edge

theorem ClosedMixedReach.append_primitive [IsAlgClosed E]
    {D : Derivation ℤ E E} {F₀ F : IntermediateField ℂ E}
    (h : ClosedMixedReach D F₀ F) {x : E} (hx : D x ∈ F) :
    ∃ G : IntermediateField ℂ E, F≤G ∧ x∈G ∧ ClosedMixedReach D F₀ G := by
  obtain ⟨G,hFG,hxG,hG⟩ := (ClosedLiouvillianReach.base h.stable h.closed).append_primitive hx
  exact ⟨G,hFG,hxG,h.append_closedLiouvillian hG⟩

/-- Induction on the first occurrence of the simple optimizer chart
in a finite genuinely mixed closed tower. -/
theorem simpleCover_mixed_tower_excludes_chart
    (D : Derivation ℤ E E) {F₀ G : IntermediateField ℂ E}
    (hT : ClosedMixedReach D F₀ G)
    {u t b r : E} (hu : Transcendental ℂ u) (hu₀ : u ∈ F₀) (ht₀ : t ∉ F₀)
    (hb : (5/4)*b^2-u*b+simpleHypConstant t=0)
    (hr : r^2=(simpleHypW t^2+b^2)/(1-simpleHypZ t)^2)
    (hlog : D (simpleCurveLog u (simpleHypZ t) (simpleHypW t) b r) =
      D (simpleCurveLogArg r)/simpleCurveLogArg r)
    (hconst : ∀ x : E, D x=0 → ∃ c : ℂ, algebraMap ℂ E c=x)
    (hc₀ : ∀ c : ℂ, D (algebraMap ℂ E c)=0) : t ∉ G := by
  induction hT with
  | base _ _ => exact ht₀
  | @elementary F G h hFG stable closed edge ih =>
    letI : IsAlgClosed F := h.closed
    letI : IsAlgClosed G := closed
    exact simpleCover_mixed_edge_excludes_chart D F G hFG h.stable stable (Or.inl edge)
      hu (h.le hu₀) ih hb hr hlog hconst hc₀
  | @linear F G h hFG stable closed edge ih =>
    letI : IsAlgClosed F := h.closed
    letI : IsAlgClosed G := closed
    exact simpleCover_mixed_edge_excludes_chart D F G hFG h.stable stable (Or.inr (Or.inl edge))
      hu (h.le hu₀) ih hb hr hlog hconst hc₀
  | @fixedCurve F G h hFG stable closed edge ih =>
    letI : IsAlgClosed F := h.closed
    letI : IsAlgClosed G := closed
    exact simpleCover_mixed_edge_excludes_chart D F G hFG h.stable stable (Or.inr (Or.inr edge))
      hu (h.le hu₀) ih hb hr hlog hconst hc₀

theorem simpleAmbient_chart_excluded_from_mixed_tower {u : ℝ} (hu : SimpleParameter u)
    (hd : deriv simpleOptimumY u ≠ 0)
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hT : ClosedMixedReach Differential.deriv (optimizerInputClosure u) G) :
    simpleAmbientChart hu ∉ G := by
  obtain ⟨_,_,hb,hr,_,_,hlog⟩ := simpleAmbient_branch hu
  exact simpleCover_mixed_tower_excludes_chart Differential.deriv hT
    (algebraicGerm_parameter_transcendental u) (optimizerInput_mem_closure u)
    (simpleAmbient_chart_not_mem_base hu hd) hb hr hlog
    (fun _ hc => algebraicGerm_only_complex_constants u hc)
    (algebraicGerm_complex_constant_deriv u)

#print axioms simpleAmbient_chart_excluded_from_mixed_tower
end Vienna08
