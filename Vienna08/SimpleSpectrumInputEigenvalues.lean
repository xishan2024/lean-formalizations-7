module
public import Vienna08.RepeatedSpectralLog
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

open Polynomial Matrix
open scoped Matrix

namespace Vienna08

noncomputable def simpleInputRadius (u : ℝ) := Real.sqrt (u^2+(1/2 : ℝ)^2)

theorem simpleInputRadius_sq (u : ℝ) : (simpleInputRadius u)^2 = u^2+(1/2)^2 :=
  Real.sq_sqrt (by positivity)

theorem simpleInputRadius_bounds {u : ℝ} (hu : SimpleParameter u) :
    1/3 < simpleInputRadius u ∧ simpleInputRadius u < 5/8 := by
  have hp : 0 ≤ simpleInputRadius u := Real.sqrt_nonneg _
  have hs := simpleInputRadius_sq u
  have hU : u^2 < (1/3 : ℝ)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hu.2) (by linarith [hu.1] : 0 < (1/3 : ℝ)+u)]
  constructor <;> nlinarith

noncomputable def simpleInputEigenvalues (u : ℝ) (k : Fin 4) : ℝ :=
  (if k=0 then 1+simpleInputRadius u else if k=1 then 1-simpleInputRadius u
    else if k=2 then 3/8 else 1/8)/(5/2)

theorem simpleInputEigenvalues_strictAnti {u : ℝ} (hu : SimpleParameter u) :
    StrictAnti (simpleInputEigenvalues u) := by
  have h := simpleInputRadius_bounds hu
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals simp_all [simpleInputEigenvalues] <;> norm_num at * <;> linarith

theorem simpleInputEigenvalues_positive {u : ℝ} (hu : SimpleParameter u) (k : Fin 4) :
    0 < simpleInputEigenvalues u k := by
  have h := simpleInputRadius_bounds hu
  fin_cases k <;> norm_num [simpleInputEigenvalues] <;> linarith

noncomputable def simpleEvenBlock (u : ℝ) : Matrix Qubit Qubit ℂ :=
  !![((1+u)/(5/2 : ℝ) : ℝ), ((1/2)/(5/2 : ℝ) : ℝ);
      ((1/2)/(5/2 : ℝ) : ℝ), ((1-u)/(5/2 : ℝ) : ℝ)]

noncomputable def simpleOddBlock : Matrix Qubit Qubit ℂ :=
  !![((3/8)/(5/2) : ℝ),0; 0, ((1/8)/(5/2) : ℝ)]

theorem simpleSpectrum_block (u : ℝ) :
    chartOrder (simpleSpectrumFamily u) = Matrix.fromBlocks (simpleEvenBlock u) 0 0 simpleOddBlock := by
  ext (i|i) (j|j) <;>
    rcases qubitZeroOrOne i with rfl|rfl <;> rcases qubitZeroOrOne j with rfl|rfl
  all_goals
    norm_num [simpleSpectrumFamily,chartOrder,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,
      Matrix.submatrix_apply,evenOddBasis,simpleEvenBlock,simpleOddBlock,rho] <;> ring

theorem simpleEven_trace (u : ℝ) :
    (simpleEvenBlock u).trace =
      (simpleInputEigenvalues u 0 : ℂ)+(simpleInputEigenvalues u 1 : ℂ) := by
  norm_num [Matrix.trace,Matrix.diag,Fin.sum_univ_two,simpleEvenBlock,simpleInputEigenvalues]
  push_cast
  ring

theorem simpleEven_det (u : ℝ) :
    (simpleEvenBlock u).det =
      (simpleInputEigenvalues u 0 : ℂ)*(simpleInputEigenvalues u 1 : ℂ) := by
  have hr := congrArg Complex.ofReal (simpleInputRadius_sq u)
  push_cast at hr
  norm_num [Matrix.det_fin_two,simpleEvenBlock,simpleInputEigenvalues]
  push_cast
  linear_combination (4/25 : ℂ)*hr

theorem simpleOdd_trace (u : ℝ) :
    simpleOddBlock.trace =
      (simpleInputEigenvalues u 2 : ℂ)+(simpleInputEigenvalues u 3 : ℂ) := by
  norm_num [Matrix.trace,Matrix.diag,Fin.sum_univ_two,simpleOddBlock,simpleInputEigenvalues]

theorem simpleOdd_det (u : ℝ) :
    simpleOddBlock.det =
      (simpleInputEigenvalues u 2 : ℂ)*(simpleInputEigenvalues u 3 : ℂ) := by
  norm_num [Matrix.det_fin_two,simpleOddBlock,simpleInputEigenvalues]

theorem simpleSpectrumFamily_charpoly (u : ℝ) :
    (simpleSpectrumFamily u).charpoly =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (simpleInputEigenvalues u k : ℂ)) := by
  have h0 : (chartOrder (simpleSpectrumFamily u)).charpoly = (simpleSpectrumFamily u).charpoly :=
    Matrix.charpoly_reindex evenOddBasis _
  rw [← h0,simpleSpectrum_block,Matrix.charpoly_fromBlocks_zero₁₂,Matrix.charpoly_fin_two,
    Matrix.charpoly_fin_two,simpleEven_trace,simpleEven_det,simpleOdd_trace,simpleOdd_det,
    Fin.prod_univ_four,map_add,map_mul,map_add,map_mul]
  ring

end Vienna08
