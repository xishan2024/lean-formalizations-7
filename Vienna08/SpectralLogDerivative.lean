module

public import Vienna08.TraceLogGradient

@[expose] public section

open Set Matrix MeasureTheory
open scoped Interval BigOperators ComplexOrder

namespace Vienna08
set_option maxHeartbeats 500000

noncomputable def scalarLogDivDiff (a b : ℝ) : ℝ :=
  if a = b then a⁻¹ else (Real.log a - Real.log b)/(a-b)

private theorem continuous_scalarSegment (a : ℝ) :
    Continuous (fun u : ℝ => 1-u+u*a) :=
  (continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)

theorem scalar_logDivDiff_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u in (0 : ℝ)..1, 1 / ((1-u+u*a)*(1-u+u*b))) = scalarLogDivDiff a b := by
  have hc' (x : ℝ) (hx : 0 < x) :
      ContinuousOn (fun u : ℝ => (x-1) / (1-u+u*x)) (uIcc (0 : ℝ) 1) :=
    continuousOn_const.div (continuous_scalarSegment x).continuousOn fun u hu =>
      (scalarLogSegment_pos hx ((uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ hu)).ne'
  by_cases he : a = b
  · subst b
    rw [scalarLogDivDiff, ite_eq_left rfl]
    have hd (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ => t/(1-t+t*a))
          (1 / ((1-u+u*a)*(1-u+u*a))) u := by
      have hlin : HasDerivAt (fun u : ℝ => 1-u+u*a) (a-1) u := by
        have he : (fun x : ℝ => 1-x+x*a) = (fun x : ℝ => 1+(a-1)*x) := by
          funext x
          ring
        rw [he]
        change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) + fun x => (a-1)*x) (a-1) u
        simpa only [id_eq, one_mul, mul_one, zero_add] using
          (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).const_mul (a-1))
      have h := (hasDerivAt_id u).div hlin
        (scalarLogSegment_pos ha ((uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ hu)).ne'
      convert h using 1 <;> (try simp only [id_eq, one_mul, pow_two]) <;> congr 1 <;> ring
    have hi : ContinuousOn (fun u : ℝ => 1 / ((1-u+u*a)*(1-u+u*a))) (uIcc (0 : ℝ) 1) :=
      continuousOn_const.div ((continuous_scalarSegment a).mul (continuous_scalarSegment a)).continuousOn
        (fun u hu => mul_ne_zero
          (scalarLogSegment_pos ha ((uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ hu)).ne'
          (scalarLogSegment_pos ha ((uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ hu)).ne')
    simpa [one_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable
  · rw [scalarLogDivDiff, ite_eq_right he]
    apply (eq_div_iff (sub_ne_zero.mpr he)).2
    rw [← intervalIntegral.integral_mul_const, ← scalar_log_integral ha, ← scalar_log_integral hb,
      ← intervalIntegral.integral_sub (hc' a ha).intervalIntegrable (hc' b hb).intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro u hu
    have h1 := (scalarLogSegment_pos ha ((uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ hu)).ne'
    have h2 := (scalarLogSegment_pos hb ((uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ hu)).ne'
    field_simp [h1,h2]
    ring

theorem dLog_diagonal_entry (s : Basis → ℝ) (hs : ∀ i, 0 < s i)
    (V : Operator) (i j : Basis) :
    dLog (diagonal fun i => (s i : ℂ)) V i j =
      V i j * (scalarLogDivDiff (s i) (s j) : ℂ) := by
  unfold dLog
  calc
    _ = ∫ u in (0 : ℝ)..1, V i j *
        ((1 / ((1-u+u*s i)*(1-u+u*s j)) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      let d : Basis → ℂ := fun k => ((1-u+u*s k : ℝ) : ℂ)
      have hd : ∀ k, d k ≠ 0 := fun k =>
        Complex.ofReal_ne_zero.mpr (scalarLogSegment_pos (hs k)
          ((Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ hu)).ne'
      have hInv : (diagonal d)⁻¹ = diagonal (fun k => (d k)⁻¹) := by
        apply Matrix.inv_eq_right_inv
        rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext k
        exact mul_inv_cancel₀ (hd k)
      change ((logSegment (diagonal fun k => (s k : ℂ)) u)⁻¹ * V *
          (logSegment (diagonal fun k => (s k : ℂ)) u)⁻¹) i j = _
      rw [logSegment_diagonal s u, hInv, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [d, one_div, Complex.ofReal_inv, Complex.ofReal_mul, _root_.mul_inv_rev]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, scalar_logDivDiff_integral (hs i) (hs j)]

noncomputable def spectralDividedDifference (s : Basis → ℝ) (V : Operator) : Operator :=
  fun i j => V i j * (scalarLogDivDiff (s i) (s j) : ℂ)

theorem dLog_diagonal (s : Basis → ℝ) (hs : ∀ i, 0 < s i) (V : Operator) :
    dLog (diagonal fun i => (s i : ℂ)) V = spectralDividedDifference s V := by
  ext i j
  exact dLog_diagonal_entry s hs V i j

noncomputable local instance : NormedAddCommGroup Operator := Matrix.normedAddCommGroup
noncomputable local instance : NormedSpace ℂ Operator := Matrix.normedSpace
noncomputable local instance : NormedSpace ℝ Operator := Matrix.normedSpace
noncomputable local instance : ENormedAddMonoid Operator :=
  inferInstanceAs (ENormedAddMonoid (Basis → Basis → ℂ))

noncomputable def dLogIntegrand (A V : Operator) (u : ℝ) : Operator :=
  (logSegment A u)⁻¹ * V * (logSegment A u)⁻¹

theorem dLogIntegrand_intervalIntegrable {A : Operator} (hA : A.PosDef) (V : Operator) :
    IntervalIntegrable (dLogIntegrand A V) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
  have h := continuousOn_logSegment_inv hA
  exact (h.mul continuousOn_const).mul h

theorem dLog_integral {A : Operator} (hA : A.PosDef) (V : Operator) :
    dLog A V = ∫ u in (0 : ℝ)..1, dLogIntegrand A V u := by
  ext i j
  let L₁ : (Basis → Basis → ℂ) →L[ℂ] (Basis → ℂ) := ContinuousLinearMap.proj i
  let L₂ : (Basis → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  let L : Operator →L[ℂ] ℂ := L₂.comp L₁
  exact L.intervalIntegral_comp_comm (dLogIntegrand_intervalIntegrable hA V)

theorem dLog_conj (U : unitary Operator) {A : Operator} (hA : A.PosDef)
    (hUA : (Unitary.conjStarAlgAut ℂ Operator U A).PosDef) (V : Operator) :
    dLog (Unitary.conjStarAlgAut ℂ Operator U A) (Unitary.conjStarAlgAut ℂ Operator U V) =
      Unitary.conjStarAlgAut ℂ Operator U (dLog A V) := by
  let φ := (Unitary.conjStarAlgAut ℂ Operator U).toAlgEquiv
  let L : Operator →L[ℂ] Operator := φ.toLinearMap.toContinuousLinearMap
  rw [dLog_integral hUA, dLog_integral hA]
  change (∫ u in (0 : ℝ)..1, dLogIntegrand (φ A) (φ V) u) =
    L (∫ u in (0 : ℝ)..1, dLogIntegrand A V u)
  calc
    _ = ∫ u in (0 : ℝ)..1, L (dLogIntegrand A V u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hp := (Matrix.isUnit_iff_isUnit_det (logSegment A u)).mp
        (logSegment_isUnit hA ((uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ hu))
      have hi : (φ (logSegment A u))⁻¹ = φ ((logSegment A u)⁻¹) := by
        apply Matrix.inv_eq_right_inv
        rw [← map_mul, Matrix.mul_nonsing_inv _ hp, map_one]
      change (logSegment (Unitary.conjStarAlgAut ℂ Operator U A) u)⁻¹ * φ V *
        (logSegment (Unitary.conjStarAlgAut ℂ Operator U A) u)⁻¹ = φ _
      rw [logSegment_conj U A u]
      change (φ (logSegment A u))⁻¹ * φ V * (φ (logSegment A u))⁻¹ = φ _
      rw [hi]
      simp only [dLogIntegrand, map_mul]
    _ = _ := L.intervalIntegral_comp_comm (dLogIntegrand_intervalIntegrable hA V)

/-- The exact divided differences in any supplied unitary eigenbasis, with
the repeated-eigenvalue case included. -/
theorem dLog_spectral (U : unitary Operator) (s : Basis → ℝ) (hs : ∀ i, 0 < s i)
    (hUA : (Unitary.conjStarAlgAut ℂ Operator U (diagonal fun i => (s i : ℂ))).PosDef)
    (V : Operator) :
    dLog (Unitary.conjStarAlgAut ℂ Operator U (diagonal fun i => (s i : ℂ)))
      (Unitary.conjStarAlgAut ℂ Operator U V) =
      Unitary.conjStarAlgAut ℂ Operator U (spectralDividedDifference s V) := by
  have hA : (diagonal fun i => (s i : ℂ)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr (fun i => Complex.pos_iff.mpr ⟨hs i, by simp⟩)
  rw [dLog_conj U hA hUA, dLog_diagonal s hs]

end Vienna08
