module

public import Vienna08.TiltedChangeOfVariables

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder

namespace Vienna08

noncomputable def entropyForce (ρ : Operator) (q : Coord) : Coord :=
  fun i => (ρ * dLog (affineState pauliBasis q) (chartDirection pauliBasis (Pi.single i 1))).trace.re

theorem tiltedGradient_eq_barrier_sub_force (ρ : Operator) (t : ℝ) (q : Coord) :
    tiltedGradient ρ t q = tiltedGradient ρ 0 q - t • entropyForce ρ q := by
  funext i
  simp only [tiltedGradient, tiltedDirectional, entropyForce, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, zero_mul, sub_zero]

theorem hasDerivAt_tiltedGradient_parameter (ρ : Operator) (t : ℝ) (q : Coord) :
    HasDerivAt (fun s : ℝ => tiltedGradient ρ s q) (-(entropyForce ρ q)) t := by
  let L : ℝ →L[ℝ] Coord :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (entropyForce ρ q)
  have hL := (L.hasFDerivAt (x := t)).hasDerivAt
  change HasDerivAt (fun s : ℝ => s • entropyForce ρ q)
    ((1 : ℝ) • entropyForce ρ q) t at hL
  have h := (hasDerivAt_const t (tiltedGradient ρ 0 q)).sub hL
  have h' : HasDerivAt (fun s : ℝ => tiltedGradient ρ 0 q - s • entropyForce ρ q)
      (-(entropyForce ρ q)) t := by
    simp only [one_smul, zero_sub] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards with s
    rfl
  simpa only [← tiltedGradient_eq_barrier_sub_force] using h'

noncomputable def hessianMatrix (ρ : Operator) (t : ℝ) (q : Coord) :
    Matrix (Fin 15) (Fin 15) ℝ :=
  fun i j => tiltedSecondDirectional ρ t q (Pi.single i 1) (Pi.single j 1)

noncomputable def entropyHessianMatrix (ρ : Operator) (q : Coord) :
    Matrix (Fin 15) (Fin 15) ℝ :=
  fun i j =>
    -(ρ * dLogMixedMatrix (affineState pauliBasis q)
      (chartDirection pauliBasis (Pi.single i 1))
      (chartDirection pauliBasis (Pi.single j 1))).trace.re

theorem hessianMatrix_eq_pencil (ρ : Operator) (t : ℝ) (q : Coord) :
    hessianMatrix ρ t q =
      hessianMatrix ρ 0 q + t • entropyHessianMatrix ρ q := by
  ext i j
  simp only [hessianMatrix, entropyHessianMatrix, tiltedSecondDirectional, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, zero_mul, sub_zero, mul_neg, sub_eq_add_neg]
  ring

set_option maxRecDepth 2000 in
theorem hessianMatrix_eq_toMatrix (ρ : Operator) (t : ℝ)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    hessianMatrix ρ t q = LinearMap.toMatrix' (tiltedHessianCLM ρ t q).toLinearMap := by
  ext i j
  symm
  calc
    _ = tiltedHessianCLM ρ t q (Pi.single j 1) i :=
      LinearMap.toMatrix'_apply (tiltedHessianCLM ρ t q).toLinearMap i j
    _ = _ := congrFun (coe_tiltedHessianCLM ρ t hq (Pi.single j 1)) i

end Vienna08
