module

public import Vienna08.OptimizerSwap

@[expose] public section

open Matrix Set
open scoped ComplexOrder

namespace Vienna08
set_option maxHeartbeats 1400000

def evenOddBasis : Basis ≃ Sum Qubit Qubit where
  toFun ij := if ij.1 = ij.2 then Sum.inl ij.1 else Sum.inr ij.1
  invFun := Sum.elim (fun i => (i,i)) (fun i => (i,1-i))
  left_inv := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> decide
  right_inv := by
    rintro (i|i) <;> fin_cases i <;> decide

def cornerShape (A : Operator) : Prop :=
  ∀ i j : Basis, i ≠ j →
    ¬ ((i = (0,0) ∧ j = (1,1)) ∨ (i = (1,1) ∧ j = (0,0))) → A i j = 0

def evenDiagonal (A : Operator) : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal fun i => A (i,i) (i,i)

def transposedOddBlock (A : Operator) : Matrix Qubit Qubit ℂ :=
  fun i j => if i = 0 then if j = 0 then A (0,1) (0,1) else A (0,0) (1,1)
    else if j = 0 then A (1,1) (0,0) else A (1,0) (1,0)

theorem partialTranspose_reindexed_cornerShape {A : Operator} (hA : cornerShape A) :
    (partialTranspose A).submatrix evenOddBasis.symm evenOddBasis.symm =
      Matrix.fromBlocks (evenDiagonal A) 0 0 (transposedOddBlock A) := by
  ext i j
  rcases i with (i|i) <;> rcases j with (j|j) <;>
    fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (change A _ _ = 0; exact hA _ _ (by decide) (by decide))

theorem partialTranspose_det_cornerShape {A : Operator} (hA : cornerShape A) :
    (partialTranspose A).det =
      A (0,0) (0,0) * A (1,1) (1,1) *
        (A (0,1) (0,1) * A (1,0) (1,0) - A (0,0) (1,1) * A (1,1) (0,0)) := by
  rw [← Matrix.det_submatrix_equiv_self evenOddBasis.symm (partialTranspose A),
    partialTranspose_reindexed_cornerShape hA, Matrix.det_fromBlocks_zero₁₂]
  simp [evenDiagonal, transposedOddBlock, Matrix.det_fin_two, Matrix.det_diagonal,
    Fin.prod_univ_two]

theorem cornerShape_boundary_eq {A : Operator} (hA : A.PosDef)
    (hs : cornerShape A) (hb : (partialTranspose A).det = 0) :
    A (0,0) (1,1) * A (1,1) (0,0) = A (0,1) (0,1) * A (1,0) (1,0) := by
  rw [partialTranspose_det_cornerShape hs] at hb
  have h₀ : A (0,0) (0,0) ≠ 0 := ne_of_gt (hA.diag_pos (i := (0,0)))
  have h₁ : A (1,1) (1,1) ≠ 0 := ne_of_gt (hA.diag_pos (i := (1,1)))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (mul_ne_zero h₀ h₁))).symm

theorem rho_optimum_corner_sq {p δ v u : ℝ} (hρ : (rho p δ v u).PosDef)
    (htr : (rho p δ v u).trace = 1) (hent : ¬ isPPT (rho p δ v u))
    {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (rho p δ v u)) pptPauliDomain q) :
    let A := affineState pauliBasis q
    (A (0,0) (1,1)).re ^ 2 = (A (0,1) (0,1)).re * (A (1,0) (1,0)).re := by
  dsimp only
  let A := affineState pauliBasis q
  have hbd := fullrank_nonPPT_optimum_boundary hρ htr hent hq hmin
  have h := cornerShape_boundary_eq hbd.1
    (fun i j hne hp => rho_optimum_only_corner_off_diagonal hρ hq hmin hne hp) hbd.2
  have hr : A (1,1) (0,0) = A (0,0) (1,1) := by
    have ht := entropy_optimum_fixed_transpose hρ (rho_symmetric p δ v u) hq hmin
    exact congrArg (fun X : Operator => X (0,0) (1,1)) ht
  change A (0,0) (1,1) * A (1,1) (0,0) = A (0,1) (0,1) * A (1,0) (1,0) at h
  rw [hr] at h
  have hf := congrArg Complex.re h
  have hm := rho_optimum_entry_is_real hρ hq hmin (0,0) (1,1)
  have hn := rho_optimum_entry_is_real hρ hq hmin (0,1) (0,1)
  have ho := rho_optimum_entry_is_real hρ hq hmin (1,0) (1,0)
  change (A (0,0) (1,1)).im = 0 at hm
  change (A (0,1) (0,1)).im = 0 at hn
  change (A (1,0) (1,0)).im = 0 at ho
  simp only [Complex.mul_re,hm,hn,ho,mul_zero,sub_zero] at hf
  simpa only [pow_two] using hf

end Vienna08
