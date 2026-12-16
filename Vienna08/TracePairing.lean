module

public import Vienna08.ResolventHessian
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.Operator
open Matrix

namespace Vienna08

theorem trace_mul_psd_nonneg {A Y : Operator} (hA : A.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (A * Y).trace := by
  let S := CFC.sqrt A
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hsq : S * S = A := by simpa only [S, pow_two] using CFC.sq_sqrt A hA.nonneg
  have hC : (S * Y * S).PosSemidef := by
    simpa only [hS.isHermitian.eq, Matrix.mul_assoc] using hY.conjTranspose_mul_mul_same S
  have htr : (S * Y * S).trace = (A * Y).trace := by
    rw [Matrix.trace_mul_comm (S * Y) S, ← Matrix.mul_assoc, hsq]
  rw [← htr]
  exact hC.trace_nonneg

theorem trace_mul_pd_pos {A Y : Operator} (hA : A.PosDef) (hY : Y.PosSemidef)
    (hYne : Y ≠ 0) : 0 < (A * Y).trace.re := by
  let S := CFC.sqrt A
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hsq : S * S = A := by simpa only [S, pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hC : (S * Y * S).PosSemidef := by
    simpa only [hS.isHermitian.eq, Matrix.mul_assoc] using hY.conjTranspose_mul_mul_same S
  have htr : (S * Y * S).trace = (A * Y).trace := by
    rw [Matrix.trace_mul_comm (S * Y) S, ← Matrix.mul_assoc, hsq]
  have hn : S * Y * S ≠ 0 := by
    intro h
    have ha : A * Y * A = 0 := by
      calc
        A * Y * A = S * (S * Y * S) * S := by rw [← hsq]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h, mul_zero, zero_mul]
    have hd := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    apply hYne
    calc
      Y = A⁻¹ * (A * Y * A) * A⁻¹ := by
        calc
          Y = (A⁻¹ * A) * Y * (A * A⁻¹) := by
            rw [Matrix.nonsing_inv_mul A hd, Matrix.mul_nonsing_inv A hd, one_mul, mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [ha, mul_zero, zero_mul]
  have hp : 0 < (S * Y * S).trace :=
    lt_of_le_of_ne hC.trace_nonneg (Ne.symm fun hz => hn (hC.trace_eq_zero_iff.mp hz))
  rw [← htr]
  exact (Complex.pos_iff.mp hp).1

theorem trace_resolventHessian_pos {A R V : Operator} (hA : A.PosDef) (hR : R.PosDef)
    (hV : V.IsHermitian) (hVne : V ≠ 0) :
    0 < (A * (R * V * R * V * R)).trace.re :=
  trace_mul_pd_pos hA (resolventHessian_psd hR.posSemidef hV) (resolventHessian_ne_zero hR hV hVne)

noncomputable def traceLogCurvature (ρ A V : Operator) : ℝ :=
  ∫ u in (0 : ℝ)..1, (2 * u) *
    (ρ * ((logSegment A u)⁻¹ * V * (logSegment A u)⁻¹ *
      V * (logSegment A u)⁻¹)).trace.re

theorem traceLogCurvature_pos {ρ A V : Operator} (hρ : ρ.PosDef) (hA : A.PosDef)
    (hV : V.IsHermitian) (hne : V ≠ 0) : 0 < traceLogCurvature ρ A V := by
  let R : ℝ → Operator := fun u => (logSegment A u)⁻¹
  let Q : ℝ → Operator := fun u => ρ * (R u * V * R u * V * R u)
  have hR : ContinuousOn R (Set.Icc (0 : ℝ) 1) := continuousOn_logSegment_inv hA
  have hQ : ContinuousOn Q (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((((hR.mul continuousOn_const).mul hR).mul continuousOn_const).mul hR)
  have htr : ContinuousOn (fun u => (Q u).trace.re) (Set.Icc (0 : ℝ) 1) := by
    apply Complex.continuous_re.comp_continuousOn
    simp only [Matrix.trace, Matrix.diag]
    exact continuousOn_finsetSum _ fun i _ => (operatorEntry i i).continuous.comp_continuousOn hQ
  have hp (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
      0 < (2 * u) * (Q u).trace.re :=
    mul_pos (mul_pos (by norm_num) hu.1)
      (trace_resolventHessian_pos hρ (logSegment_posDef hA ⟨hu.1.le, hu.2⟩).inv hV hne)
  unfold traceLogCurvature
  exact intervalIntegral.integral_pos (by norm_num)
    ((continuous_const.mul continuous_id).continuousOn.mul htr)
    (fun u hu => (hp u hu).le) ⟨1, by norm_num, hp 1 (by norm_num)⟩

theorem traceLogCurvature_nonneg {ρ A V : Operator} (hρ : ρ.PosSemidef) (hA : A.PosDef)
    (hV : V.IsHermitian) : 0 ≤ traceLogCurvature ρ A V := by
  unfold traceLogCurvature
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u hu
  refine mul_nonneg (mul_nonneg (by norm_num) hu.1) ?_
  have hR := (logSegment_posDef hA hu).inv.posSemidef
  have h := trace_mul_psd_nonneg hρ (resolventHessian_psd hR hV)
  exact (Complex.nonneg_iff.mp h).1

end Vienna08
