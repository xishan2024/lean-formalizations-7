module

public import Vienna08.EntropyFiniteMinimum
public import Vienna08.PauliCompleteness

@[expose] public section

open Matrix Set
open scoped BigOperators ComplexOrder

namespace Vienna08

noncomputable def transposeCoordinates (q : Coord) : Coord :=
  pauliCoordinates (partialTranspose (affineState pauliBasis q))

theorem affineState_transposeCoordinates (q : Coord) :
    affineState pauliBasis (transposeCoordinates q) =
      partialTranspose (affineState pauliBasis q) := by
  unfold transposeCoordinates
  exact affinePauli_reconstruct (partialTranspose_preserves_hermitian (affinePauli_hermitian q))
    ((partialTranspose_preserves_trace (affineState pauliBasis q)).trans (affinePauli_trace q))

theorem transposeCoordinates_strict {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    transposeCoordinates q ∈ strictDomain pauliBasis := by
  change positiveDefinite (affineState pauliBasis (transposeCoordinates q)) ∧
    positiveDefinite (partialTranspose (affineState pauliBasis (transposeCoordinates q)))
  rw [affineState_transposeCoordinates, partialTranspose_involution]
  exact ⟨hq.2, hq.1⟩

theorem transposeCoordinates_injective : Function.Injective transposeCoordinates := by
  intro q r h
  apply affinePauli_injective
  have h' := congrArg (affineState pauliBasis) h
  rw [affineState_transposeCoordinates, affineState_transposeCoordinates] at h'
  simpa only [partialTranspose_involution] using congrArg partialTranspose h'

theorem transposeCoordinates_segment (q r : Coord) (t : ℝ) :
    transposeCoordinates (coordinateSegment q r t) =
      coordinateSegment (transposeCoordinates q) (transposeCoordinates r) t := by
  apply affinePauli_injective
  rw [affineState_transposeCoordinates, affineState_coordinateSegment,
    affineState_coordinateSegment, affineState_transposeCoordinates, affineState_transposeCoordinates]
  rfl

theorem transposeCoordinates_convexCombination (q r : Coord) {a b : ℝ}
    (hab : a + b = 1) :
    transposeCoordinates (a • q + b • r) =
      a • transposeCoordinates q + b • transposeCoordinates r := by
  simpa only [coordinateSegment, show 1 - b = a by linarith] using
    transposeCoordinates_segment q r b

theorem entropyObjective_one_add_smul (ρ : Operator) (t : ℝ) (q : Coord) :
    entropyObjective (1 + t • ρ) q =
      entropyObjective 1 q + t * entropyObjective ρ q := by
  simp only [entropyObjective, traceLog, add_mul, smul_mul_assoc, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem tiltedObjective_eq_entropy_sum (ρ : Operator) (t : ℝ) (y : Coord)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    tiltedObjective ρ t y q = entropyObjective (1 + t • ρ) q +
      entropyObjective 1 (transposeCoordinates q) - dot y q := by
  rw [entropyObjective_one_add_smul]
  unfold tiltedObjective entropyObjective
  rw [affineState_transposeCoordinates, trace_log_eq_logDet (positiveDefinite_iff_matrix.mp hq.1),
    trace_log_eq_logDet (positiveDefinite_iff_matrix.mp hq.2)]
  ring

theorem dot_convexCombination (y q r : Coord) (a b : ℝ) :
    dot y (a • q + b • r) = a * dot y q + b * dot y r := by
  unfold dot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem tiltedObjective_strictConvex {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (y : Coord) :
    StrictConvexOn ℝ (strictDomain pauliBasis) (tiltedObjective ρ t y) := by
  have hc := strictDomain_convex pauliBasis
  have hp : (1 + t • ρ).PosDef := Matrix.PosDef.one.add_posSemidef (hρ.smul ht)
  have h1 := entropyObjective_strictConvex hp
  have h2 := entropyObjective_strictConvex (ρ := (1 : Operator)) Matrix.PosDef.one
  refine ⟨hc, ?_⟩
  intro q hq r hr hqr a b ha hb hab
  have hm := hc hq hr ha.le hb.le hab
  have hi₁ := h1.2 hq hr hqr ha hb hab
  have hi₂ := h2.2 (transposeCoordinates_strict hq) (transposeCoordinates_strict hr)
    (fun h => hqr (transposeCoordinates_injective h)) ha hb hab
  rw [← transposeCoordinates_convexCombination q r hab] at hi₂
  rw [tiltedObjective_eq_entropy_sum ρ t y hm, tiltedObjective_eq_entropy_sum ρ t y hq,
    tiltedObjective_eq_entropy_sum ρ t y hr, dot_convexCombination]
  simp only [smul_eq_mul] at hi₁ hi₂ ⊢
  linarith

theorem exists_unique_tiltedObjective_minimizer {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (y : Coord) :
    ∃! q : Coord, q ∈ strictDomain pauliBasis ∧
      IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis) q := by
  obtain ⟨q, hq, hmin⟩ := exists_min_tiltedObjective hρ ht y
  refine ⟨q, ⟨hq, hmin⟩, ?_⟩
  intro r hr
  by_contra hn
  have hs := tiltedObjective_strictConvex hρ ht y
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hlt := hs.2 hr.1 hq hn hhalf hhalf hsum
  have hle := hmin (hs.1 hr.1 hq hhalf.le hhalf.le hsum)
  have hval := hr.2 hq
  change tiltedObjective ρ t y q ≤ tiltedObjective ρ t y ((1 / 2 : ℝ) • r + (1 / 2 : ℝ) • q) at hle
  change tiltedObjective ρ t y r ≤ tiltedObjective ρ t y q at hval
  simp only [smul_eq_mul] at hlt
  linarith

end Vienna08
