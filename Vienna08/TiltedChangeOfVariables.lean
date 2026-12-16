module

public import Vienna08.TiltedGradientDerivative
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder

namespace Vienna08

theorem tiltedGradient_injOn {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) : InjOn (tiltedGradient ρ t) (strictDomain pauliBasis) := by
  intro x hx y hy hxy
  exact congrArg Subtype.val
    ((tiltedGradient_injective hρ ht) (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)

theorem tiltedGradient_image_eq_univ {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    tiltedGradient ρ t '' strictDomain pauliBasis = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨q,hq⟩ := tiltedGradient_surjective hρ ht y
  exact ⟨q.1,q.2,hq⟩

set_option maxRecDepth 2500 in
theorem tiltedHessianCLM_det_pos {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    0 < (tiltedHessianCLM ρ t q).det := by
  let D := (tiltedHessianCLM ρ t q).toLinearMap
  let M := LinearMap.toMatrix' D
  have hentry (i j : Fin 15) : M i j =
      tiltedSecondDirectional ρ t q (Pi.single i 1) (Pi.single j 1) := by
    calc
      M i j = D (Pi.single j 1) i := LinearMap.toMatrix'_apply D i j
      _ = _ := congrFun (coe_tiltedHessianCLM ρ t hq (Pi.single j 1)) i
  have hpos : M.PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      simpa only [star_trivial, hentry] using
        tiltedSecondDirectional_symm ρ t q (Pi.single j 1) (Pi.single i 1)
    · intro v hv
      have hmv : M *ᵥ v = tiltedHessianCLM ρ t q v := by
        rw [← Matrix.toLin'_apply, show M = LinearMap.toMatrix' D from rfl,
          Matrix.toLin'_toMatrix']
        rfl
      have hp := tiltedSecondDirectional_diagonal_pos hρ ht hq hv
      rw [tiltedSecondDirectional_eq_dot_hessian ρ t hq, ← coe_tiltedHessianCLM ρ t hq] at hp
      rw [hmv]
      simpa only [star_trivial, dotProduct, dot, mul_comm] using hp
  change 0 < LinearMap.det D
  calc
    0 < M.det := hpos.det_pos
    _ = LinearMap.det D := LinearMap.det_toMatrix' D

theorem integral_tiltedGradient_change_variables {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (g : Coord → Coord) :
    (∫ y : Coord, g y) =
      ∫ x in strictDomain pauliBasis,
        |(tiltedHessianCLM ρ t x).det| • g (tiltedGradient ρ t x) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := tiltedGradient ρ t) (f' := tiltedHessianCLM ρ t)
    strictPauliDomain_open.measurableSet
    (fun x hx => (hasStrictFDerivAt_tiltedGradient ρ t hx).hasFDerivAt.hasFDerivWithinAt)
    (tiltedGradient_injOn hρ ht) g
  rw [tiltedGradient_image_eq_univ hρ ht, Measure.restrict_univ] at h
  exact h

theorem integral_tiltedGradient_change_variables_det {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (g : Coord → Coord) :
    (∫ y : Coord, g y) =
      ∫ x in strictDomain pauliBasis,
        (tiltedHessianCLM ρ t x).det • g (tiltedGradient ρ t x) := by
  rw [integral_tiltedGradient_change_variables hρ ht g]
  apply setIntegral_congr_fun strictPauliDomain_open.measurableSet
  intro x hx
  simp only [abs_of_pos (tiltedHessianCLM_det_pos hρ ht hx)]

end Vienna08
