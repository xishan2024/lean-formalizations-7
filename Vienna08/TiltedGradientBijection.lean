module

public import Vienna08.TiltedStationaryPoint

@[expose] public section

open Matrix Set MeasureTheory
open scoped BigOperators ComplexOrder Matrix.Norms.Operator

namespace Vienna08

theorem intervalIntegrable_dLogKernel {A : Operator} (hA : A.PosDef)
    (V : Operator) (i j : Basis) :
    IntervalIntegrable (fun u : ℝ =>
      ((logSegment A u)⁻¹ * V * (logSegment A u)⁻¹) i j) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
  have hR := continuousOn_logSegment_inv hA
  exact (operatorEntry i j).continuous.comp_continuousOn ((hR.mul continuousOn_const).mul hR)

theorem dLog_add_direction {A : Operator} (hA : A.PosDef) (V W : Operator) :
    dLog A (V + W) = dLog A V + dLog A W := by
  ext i j
  simp only [dLog, mul_add, add_mul, Matrix.add_apply]
  exact intervalIntegral.integral_add (intervalIntegrable_dLogKernel hA V i j)
    (intervalIntegrable_dLogKernel hA W i j)

theorem dLog_smul_direction (A V : Operator) (c : ℝ) :
    dLog A (c • V) = c • dLog A V := by
  ext i j
  simp only [dLog, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    intervalIntegral.integral_smul]

theorem chartDirection_add_real (v w : Coord) :
    chartDirection pauliBasis (v + w) = chartDirection pauliBasis v + chartDirection pauliBasis w := by
  ext i j
  simp only [chartDirection, Pi.add_apply, Matrix.add_apply, Complex.ofReal_add, add_mul,
    Finset.sum_add_distrib]

theorem chartDirection_smul_real (c : ℝ) (v : Coord) :
    chartDirection pauliBasis (c • v) = c • chartDirection pauliBasis v := by
  ext i j
  simp only [chartDirection, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Matrix.smul_apply,
    Complex.real_smul, ← Finset.mul_sum, mul_assoc]

noncomputable def tiltedDirectionalLinear (ρ : Operator) (t : ℝ) {q : Coord}
    (hq : q ∈ strictDomain pauliBasis) : Coord →ₗ[ℝ] ℝ where
  toFun := tiltedDirectional ρ t q
  map_add' v w := by
    have hA := positiveDefinite_iff_matrix.mp hq.1
    have hT := positiveDefinite_iff_matrix.mp hq.2
    have hPT (V W : Operator) :
        partialTranspose (V + W) = partialTranspose V + partialTranspose W := rfl
    unfold tiltedDirectional
    simp only [chartDirection_add_real, hPT, dLog_add_direction hA, dLog_add_direction hT,
      mul_add, Matrix.trace_add, Complex.add_re]
    ring
  map_smul' c v := by
    have hPT (V : Operator) :
        partialTranspose (c • V) = c • partialTranspose V := rfl
    unfold tiltedDirectional
    simp only [chartDirection_smul_real, hPT, dLog_smul_direction, Matrix.mul_smul,
      Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul]
    ring

theorem tiltedDirectional_eq_dot_gradient (ρ : Operator) (t : ℝ) {q : Coord}
    (hq : q ∈ strictDomain pauliBasis) (v : Coord) :
    tiltedDirectional ρ t q v = dot (tiltedGradient ρ t q) v := by
  classical
  let L := tiltedDirectionalLinear ρ t hq
  have hv : v = ∑ i : Fin 15, v i • (Pi.single i (1 : ℝ) : Coord) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi.symm, mul_zero]
    · simp
  change L v = _
  calc
    L v = L (∑ i : Fin 15, v i • (Pi.single i (1 : ℝ) : Coord)) := congrArg L hv
    _ = dot (tiltedGradient ρ t q) v := by
      rw [map_sum]
      unfold dot
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      change v i * tiltedDirectional ρ t q (Pi.single i 1) =
        tiltedDirectional ρ t q (Pi.single i 1) * v i
      exact mul_comm _ _

theorem tiltedGradient_injective {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (fun q : strictDomain pauliBasis => tiltedGradient ρ t q.1) := by
  intro q r h
  let y := tiltedGradient ρ t q.1
  change y = tiltedGradient ρ t r.1 at h
  have hq : ∀ v : Coord, tiltedDirectional ρ t q.1 v = dot y v :=
    tiltedDirectional_eq_dot_gradient ρ t q.2
  have hr (v : Coord) : tiltedDirectional ρ t r.1 v = dot y v := by
    rw [tiltedDirectional_eq_dot_gradient ρ t r.2, ← h]
  obtain ⟨x, _, hu⟩ := exists_unique_tilted_stationaryPoint hρ ht y
  exact Subtype.ext ((hu q.1 ⟨q.2, hq⟩).trans (hu r.1 ⟨r.2, hr⟩).symm)

theorem tiltedGradient_bijective {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    Function.Bijective (fun q : strictDomain pauliBasis => tiltedGradient ρ t q.1) :=
  ⟨tiltedGradient_injective hρ ht, tiltedGradient_surjective hρ ht⟩

end Vienna08
