module

public import Vienna08.EntropyLowerSemicontinuity
public import Vienna08.HessianDifferentiation
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

open Set Filter Matrix
open scoped BigOperators Topology ComplexOrder

namespace Vienna08

def coordinateSegment (q r : Coord) (t : ℝ) : Coord :=
  (1 - t) • q + t • r

theorem continuous_coordinateSegment (q r : Coord) : Continuous (coordinateSegment q r) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem affineState_coordinateSegment (B : Fin 15 → Operator) (q r : Coord) (t : ℝ) :
    affineState B (coordinateSegment q r t) =
      affineState B q + t • (affineState B r - affineState B q) := by
  ext i j
  simp only [coordinateSegment, affineState, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.real_smul]
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem entropyObjective_strictConvexOn_of_positive {ρ : Operator} (hρ : ρ.PosDef)
    {D : Set Coord} (hO : IsOpen D) (hC : Convex ℝ D)
    (hD : ∀ q ∈ D, positiveDefinite (affineState pauliBasis q)) :
    StrictConvexOn ℝ D (entropyObjective ρ) := by
  refine ⟨hC, ?_⟩
  intro q hq r hr hqr a b ha hb hab
  let P := coordinateSegment q r
  let A := affineState pauliBasis q
  let V := affineState pauliBasis r - A
  let F := fun t => entropyObjective ρ (P t)
  have hV : V.IsHermitian :=
    (hermitian_iff_matrix.mp (affinePauli_hermitian r)).sub
      (hermitian_iff_matrix.mp (affinePauli_hermitian q))
  have hVne : V ≠ 0 := fun hz => hqr (affinePauli_injective (sub_eq_zero.mp hz)).symm
  have hP : Continuous P := continuous_coordinateSegment q r
  have hmem : MapsTo P (Icc (0 : ℝ) 1) D := by
    intro t ht
    exact hC hq hr (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hF : ContinuousOn F (Icc (0 : ℝ) 1) :=
    (entropyObjective_continuousOn_of_positive ρ hD).comp hP.continuousOn hmem
  have hstrict : StrictConvexOn ℝ (Icc (0 : ℝ) 1) F := by
    apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _) hF
    intro t ht
    let M := affineState pauliBasis (P t)
    have hp : M.PosDef := positiveDefinite_iff_matrix.mp (hD _ (hmem ht))
    have hneigh : ∀ᶠ s : ℝ in 𝓝 0, (M + s • V).PosDef := by
      have hoc := hO.mem_nhds (hmem ht)
      have hct : ContinuousAt (fun s : ℝ => P (t + s)) 0 :=
        hP.continuousAt.comp (continuous_const.add continuous_id).continuousAt
      have hct' : Tendsto (fun s : ℝ => P (t + s)) (𝓝 0) (𝓝 (P t)) := by
        simpa only [add_zero] using hct.tendsto
      filter_upwards [hct' hoc] with s hs
      have h := positiveDefinite_iff_matrix.mp (hD _ hs)
      have hEq : affineState pauliBasis (P (t + s)) = M + s • V := by
        change affineState pauliBasis (coordinateSegment q r (t+s)) =
          affineState pauliBasis (coordinateSegment q r t) + s • V
        rw [affineState_coordinateSegment, affineState_coordinateSegment, add_smul, add_assoc]
      rwa [hEq] at h
    let G := fun s : ℝ => -traceLog ρ (M + s • V)
    have he : G = fun s => F (t + s) := by
      funext s
      change -traceLog ρ (M + s • V) = -traceLog ρ (affineState pauliBasis (P (t+s)))
      apply congrArg (fun Z => -traceLog ρ Z)
      change affineState pauliBasis (coordinateSegment q r t) + s • V =
        affineState pauliBasis (coordinateSegment q r (t+s))
      rw [affineState_coordinateSegment, affineState_coordinateSegment, add_smul, add_assoc]
    have hd := (hasDerivAt_deriv_negTraceLog_line (ρ := ρ) hp hneigh).deriv
    change deriv (deriv G) 0 = _ at hd
    rw [he, show deriv (fun s : ℝ => F (t+s)) = fun s => deriv F (t+s) from
      funext (fun s => deriv_comp_const_add F t s), deriv_comp_const_add, add_zero] at hd
    change 0 < deriv (deriv F) t
    rw [hd]
    exact traceLogCurvature_pos hρ hp hV hVne
  have hineq := hstrict.2 (x := 0) (y := 1) (by norm_num) (by norm_num) (by norm_num) ha hb hab
  have hc : 1 - b = a := by linarith
  simpa [F, P, coordinateSegment, hc, smul_eq_mul] using hineq

theorem entropyObjective_strictConvex {ρ : Operator} (hρ : ρ.PosDef) :
    StrictConvexOn ℝ (strictDomain pauliBasis) (entropyObjective ρ) :=
  entropyObjective_strictConvexOn_of_positive hρ strictPauliDomain_open
    (strictDomain_convex pauliBasis) (fun _ hq => hq.1)

theorem entropyObjective_convexOn_of_psd {ρ : Operator} (hρ : ρ.PosSemidef)
    {D : Set Coord} (hO : IsOpen D) (hC : Convex ℝ D)
    (hD : ∀ q ∈ D, positiveDefinite (affineState pauliBasis q)) :
    ConvexOn ℝ D (entropyObjective ρ) := by
  refine ⟨hC, ?_⟩
  intro q hq r hr a b ha hb hab
  let P := coordinateSegment q r
  let A := affineState pauliBasis q
  let V := affineState pauliBasis r - A
  let F := fun t => entropyObjective ρ (P t)
  have hV : V.IsHermitian :=
    (hermitian_iff_matrix.mp (affinePauli_hermitian r)).sub
      (hermitian_iff_matrix.mp (affinePauli_hermitian q))
  have hP : Continuous P := continuous_coordinateSegment q r
  have hmem : MapsTo P (Icc (0 : ℝ) 1) D := by
    intro t ht
    exact hC hq hr (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hF : ContinuousOn F (Icc (0 : ℝ) 1) :=
    (entropyObjective_continuousOn_of_positive ρ hD).comp hP.continuousOn hmem
  have derivs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ (deriv F) t ∧
        0 ≤ deriv (deriv F) t := by
    let M := affineState pauliBasis (P t)
    have hp : M.PosDef := positiveDefinite_iff_matrix.mp (hD _ (hmem ht))
    have hneigh : ∀ᶠ s : ℝ in 𝓝 0, (M + s • V).PosDef := by
      have hoc := hO.mem_nhds (hmem ht)
      have hct : ContinuousAt (fun s : ℝ => P (t + s)) 0 :=
        hP.continuousAt.comp (continuous_const.add continuous_id).continuousAt
      have hct' : Tendsto (fun s : ℝ => P (t + s)) (𝓝 0) (𝓝 (P t)) := by
        simpa only [add_zero] using hct.tendsto
      filter_upwards [hct' hoc] with s hs
      have h := positiveDefinite_iff_matrix.mp (hD _ hs)
      have hEq : affineState pauliBasis (P (t + s)) = M + s • V := by
        change affineState pauliBasis (coordinateSegment q r (t+s)) =
          affineState pauliBasis (coordinateSegment q r t) + s • V
        rw [affineState_coordinateSegment, affineState_coordinateSegment, add_smul, add_assoc]
      rwa [hEq] at h
    let G := fun s : ℝ => -traceLog ρ (M + s • V)
    have he : G = fun s => F (t + s) := by
      funext s
      change -traceLog ρ (M + s • V) = -traceLog ρ (affineState pauliBasis (P (t+s)))
      apply congrArg (fun Z => -traceLog ρ Z)
      change affineState pauliBasis (coordinateSegment q r t) + s • V =
        affineState pauliBasis (coordinateSegment q r (t+s))
      rw [affineState_coordinateSegment, affineState_coordinateSegment, add_smul, add_assoc]
    have h₁ := (hasDerivAt_traceLog hp ρ V).neg.differentiableAt
    change DifferentiableAt ℝ G 0 at h₁
    have h₂ := (hasDerivAt_deriv_negTraceLog_line (ρ := ρ) hp hneigh)
    change HasDerivAt (deriv G) _ 0 at h₂
    have hd := h₂.deriv
    have hl : (fun s : ℝ => F (t + s)) ∘ (fun s : ℝ => s - t) = F := by
      ext s
      dsimp [Function.comp_def]
      congr 1
      ring
    have hl' : (fun s : ℝ => deriv F (t + s)) ∘ (fun s : ℝ => s - t) = deriv F := by
      ext s
      dsimp [Function.comp_def]
      congr 1
      ring
    have ht0 : t - t = 0 := sub_self t
    have hsub : DifferentiableAt ℝ (fun s : ℝ => s - t) t :=
      differentiableAt_id.sub_const t
    rw [he, ← ht0] at h₁
    have hd₁ := h₁.comp (f := fun s : ℝ => s - t) t hsub
    rw [hl] at hd₁
    have hd₂ := h₂.differentiableAt
    rw [he, show deriv (fun s : ℝ => F (t+s)) = fun s => deriv F (t+s) from
      funext (fun s => deriv_comp_const_add F t s), ← ht0] at hd₂
    have hd₂' := hd₂.comp (f := fun s : ℝ => s - t) t hsub
    rw [hl'] at hd₂'
    refine ⟨hd₁, hd₂', ?_⟩
    change deriv (deriv G) 0 = _ at hd
    rw [he, show deriv (fun s : ℝ => F (t+s)) = fun s => deriv F (t+s) from
      funext (fun s => deriv_comp_const_add F t s), deriv_comp_const_add, add_zero] at hd
    change 0 ≤ deriv (deriv F) t
    rw [hd]
    exact traceLogCurvature_nonneg hρ hp hV
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) F :=
    convexOn_of_deriv2_nonneg (convex_Icc _ _) hF
      (fun t ht => (derivs t (interior_subset ht)).1.differentiableWithinAt)
      (fun t ht => (derivs t (interior_subset ht)).2.1.differentiableWithinAt)
      (fun t ht => (derivs t (interior_subset ht)).2.2)
  have hineq := hconv.2 (x := 0) (y := 1) (by norm_num) (by norm_num) ha hb hab
  have hc : 1 - b = a := by linarith
  simpa [F, P, coordinateSegment, hc, smul_eq_mul] using hineq

theorem entropyObjective_convex {ρ : Operator} (hρ : ρ.PosSemidef) :
    ConvexOn ℝ (strictDomain pauliBasis) (entropyObjective ρ) :=
  entropyObjective_convexOn_of_psd hρ strictPauliDomain_open
    (strictDomain_convex pauliBasis) (fun _ hq => hq.1)

end Vienna08
