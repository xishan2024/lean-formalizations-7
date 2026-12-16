module

public import Vienna08.DensityBound
public import Vienna08.Expressibility
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Vienna08

def nptTest : Basis → ℂ :=
  fun l => (if l = (0, 1) then 1 else 0) + (if l = (1, 0) then -1 else 0)

theorem rho_npt_witness (p δ v u : ℝ) (hp : -1 < p) :
    expectation (partialTranspose (rho p δ v u)) nptTest = (p - v) / (1 + p) := by
  have hc : (1 : ℂ) + (p : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show (0 : ℝ) < 1+p by linarith))
  unfold nptTest
  rw [expectation_pair]
  have he :
      (((p : ℂ) + δ) / (2 * (1 + (p : ℂ))) - (v : ℂ) / (2 * (1 + (p : ℂ))) -
          (v : ℂ) / (2 * (1 + (p : ℂ))) + ((p : ℂ) - δ) / (2 * (1 + (p : ℂ)))) =
        (((p - v) / (1 + p) : ℝ) : ℂ) := by
    push_cast
    field_simp [hc]
    ring
  simp only [partialTranspose, rho, star_neg, star_one]
  norm_num at *
  convert congrArg Complex.re he using 1 <;> ring_nf
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]

theorem rho_partialTranspose_notPSD (p δ v u : ℝ) (hp : -1 < p) (hvp : p < v) :
    ¬ positiveSemidefinite (partialTranspose (rho p δ v u)) := by
  intro h
  have htest := h.2 nptTest
  rw [rho_npt_witness p δ v u hp] at htest
  exact (not_lt_of_ge htest) (div_neg_of_neg_of_pos (sub_neg.mpr hvp) (by linarith))

theorem repeatedSpectrumFamily_notSeparable (u : ℝ) :
    ¬ isSeparable (repeatedSpectrumFamily u) := by
  intro h
  exact rho_partialTranspose_notPSD (1/4) 0 (1/2) u (by norm_num) (by norm_num)
    (separable_isPPT h).2

theorem simpleSpectrumFamily_notSeparable (u : ℝ) :
    ¬ isSeparable (simpleSpectrumFamily u) := by
  intro h
  exact rho_partialTranspose_notPSD (1/4) (1/8) (1/2) u (by norm_num) (by norm_num)
    (separable_isPPT h).2

end Vienna08
