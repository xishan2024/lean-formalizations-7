module
public import Vienna08.RepeatedActualEnvelope
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Matrix Set Filter
open scoped Topology ComplexOrder
namespace Vienna08
set_option maxHeartbeats 950000

/-- Derivative in the affine coordinate x/(1+x): subtract half from the
even diagonal, add half to the odd diagonal and the two corners. -/
noncomputable def repeatedAffineD₁ : Operator := fun i j =>
  if i = j then if i.1=i.2 then -(1/2) else 1/2
  else if i.1=i.2 ∧ j.1=j.2 then 1/2 else 0

/-- Derivative in the affine coordinate s/(1+x). -/
noncomputable def repeatedAffineD₂ : Operator :=
  diagonal fun i => if i=(0,0) then 1/2 else if i=(1,1) then -(1/2) else 0

noncomputable def repeatedAffineDir (z : ℝ × ℝ) : Operator :=
  z.1 • repeatedAffineD₁ + z.2 • repeatedAffineD₂

noncomputable def repeatedAffineDensity (z : ℝ × ℝ) : Operator :=
  rho 0 0 0 0 + repeatedAffineDir z

noncomputable def repeatedProjectiveToAffine (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1/(1+z.1),z.2/(1+z.1))

noncomputable def repeatedAffineToProjective (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1/(1-z.1),z.2/(1-z.1))

theorem repeatedProjectiveAffine_inverse {z : ℝ × ℝ} (h : 0 < z.1) :
    repeatedAffineToProjective (repeatedProjectiveToAffine z) = z := by
  have hn : 1+z.1 ≠ 0 := by linarith
  apply Prod.ext <;> dsimp [repeatedAffineToProjective,repeatedProjectiveToAffine] <;>
    field_simp [hn] <;> ring

theorem repeatedAffineProjective_inverse {z : ℝ × ℝ} (h : z.1 < 1) :
    repeatedProjectiveToAffine (repeatedAffineToProjective z) = z := by
  have hn : 1-z.1 ≠ 0 := by linarith
  apply Prod.ext <;> dsimp [repeatedAffineToProjective,repeatedProjectiveToAffine] <;>
    field_simp [hn] <;> ring

theorem repeatedAffineDir_add (z w : ℝ × ℝ) :
    repeatedAffineDir (z+w) = repeatedAffineDir z + repeatedAffineDir w := by
  simp only [repeatedAffineDir,Prod.fst_add,Prod.snd_add,add_smul]
  abel

theorem repeatedAffineDir_smul (z : ℝ × ℝ) (t : ℝ) :
    repeatedAffineDir (t • z) = t • repeatedAffineDir z := by
  simp [repeatedAffineDir,smul_add,mul_smul,smul_eq_mul]

theorem repeatedAffineDensity_line (z w : ℝ × ℝ) (t : ℝ) :
    repeatedAffineDensity (z+t • w) = repeatedAffineDensity z + t • repeatedAffineDir w := by
  rw [repeatedAffineDensity,repeatedAffineDir_add,repeatedAffineDir_smul,← add_assoc]
  rfl

theorem repeatedAffineDir_hermitian (z : ℝ × ℝ) : (repeatedAffineDir z).IsHermitian := by
  apply hermitian_iff_matrix.mp
  intro ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  rcases qubitZeroOrOne i₁ with rfl|rfl <;> rcases qubitZeroOrOne i₂ with rfl|rfl <;>
    rcases qubitZeroOrOne j₁ with rfl|rfl <;> rcases qubitZeroOrOne j₂ with rfl|rfl <;>
    simp [repeatedAffineDir,repeatedAffineD₁,repeatedAffineD₂,Matrix.add_apply,Matrix.smul_apply,
      Complex.real_smul]

theorem repeatedAffineDir_ne_zero {z : ℝ × ℝ} (h : z ≠ 0) : repeatedAffineDir z ≠ 0 := by
  intro hz
  have h₁ := congrArg (fun A : Operator => (A (0,0) (1,1)).re) hz
  have h₂ := congrArg (fun A : Operator => (A (0,0) (0,0)).re) hz
  simp [repeatedAffineDir,repeatedAffineD₁,repeatedAffineD₂,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.mul_re] at h₁ h₂
  apply h
  apply Prod.ext
  · exact h₁
  · change z.2=0
    rw [h₁,zero_mul,neg_zero,zero_add] at h₂
    exact (mul_eq_zero.mp h₂).resolve_right (by positivity)

theorem repeatedAffineDensity_ofProjective {x s : ℝ} (hx : 0 < x) :
    repeatedAffineDensity (repeatedProjectiveToAffine (x,s)) = rho x 0 x s := by
  have hx' : 1+(x : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_add,Complex.ofReal_one] using
      (Complex.ofReal_ne_zero.mpr (show 1+x ≠ 0 by linarith))
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  rcases qubitZeroOrOne i₁ with rfl|rfl <;> rcases qubitZeroOrOne i₂ with rfl|rfl <;>
    rcases qubitZeroOrOne j₁ with rfl|rfl <;> rcases qubitZeroOrOne j₂ with rfl|rfl <;>
    norm_num [repeatedAffineDensity,repeatedAffineDir,repeatedAffineD₁,repeatedAffineD₂,
      repeatedProjectiveToAffine,rho,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply,
      Complex.real_smul,Complex.ofReal_div,Complex.ofReal_add] <;>
    field_simp [hx'] <;> ring

end Vienna08
