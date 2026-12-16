module

public import Vienna08.FamilyNPT
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators

namespace Vienna08

set_option maxHeartbeats 400000 in
theorem rho_quadratic (p δ v u : ℝ) (ψ : Basis → ℂ) (hp : -1 < p) :
    expectation (rho p δ v u) ψ =
    (((1 + u) * Complex.normSq (ψ (0,0)) + (1 - u) * Complex.normSq (ψ (1,1))) +
      ((p + δ) * Complex.normSq (ψ (0,1)) + (p - δ) * Complex.normSq (ψ (1,0))) +
      2 * v * ((star (ψ (0,0))) * ψ (1,1)).re) / (2 * (1 + p)) := by
  unfold expectation
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  have h01 : (0 : Basis) ≠ (0,1) := by decide
  have h10 : (0 : Basis) ≠ (1,0) := by decide
  have h11 : (1 : Basis) ≠ (0,1) := by decide
  have h12 : (1 : Basis) ≠ (1,0) := by decide
  have hD : (1 : ℝ) + p ≠ 0 := ne_of_gt (by linarith)
  norm_num [rho, h01, h10, h11, h12, h01.symm, h10.symm, h11.symm, h12.symm, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.normSq_apply]
  field_simp [hD]
  ring

theorem upperBlock_completeSquare (a b v : ℝ) (ha : a ≠ 0) (z w : ℂ) :
    a * Complex.normSq z + b * Complex.normSq w + 2 * v * (star z * w).re =
      a * Complex.normSq (z + ((v / a : ℝ) : ℂ) * w) +
      (b - v^2/a) * Complex.normSq w := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp [ha]
  ring

theorem upperBlock_strict_pos (a b v : ℝ) (ha : 0 < a) (hdet : v^2 < a*b)
    {z w : ℂ} (hzw : z ≠ 0 ∨ w ≠ 0) :
    0 < a * Complex.normSq z + b * Complex.normSq w + 2 * v * (star z * w).re := by
  rw [upperBlock_completeSquare a b v ha.ne']
  have hb : 0 < b - v^2/a := by
    rw [sub_pos, div_lt_iff₀ ha]
    simpa [mul_comm] using hdet
  by_cases hw : w = 0
  · subst w
    have hz := hzw.resolve_right (fun h => h rfl)
    have hz' : 0 < Complex.normSq z := (Complex.normSq_pos).mpr hz
    simpa using mul_pos ha hz'
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg ha.le (Complex.normSq_nonneg _))
      (mul_pos hb ((Complex.normSq_pos).mpr hw))

theorem rho_quadratic_strict_pos (p δ v u : ℝ) (ψ : Basis → ℂ)
    (hp : -1 < p) (ha : 0 < 1+u) (hdet : v^2 < (1+u)*(1-u))
    (hplus : 0 < p+δ) (hminus : 0 < p-δ) (hψ : ψ ≠ 0) :
    0 < expectation (rho p δ v u) ψ := by
  rw [rho_quadratic p δ v u ψ hp]
  apply div_pos _ (by linarith)
  by_cases hdiag : ψ (0,0) = 0 ∧ ψ (1,1) = 0
  · rw [hdiag.1, hdiag.2]
    simp
    by_cases h01 : ψ (0,1) = 0
    · have h10 : ψ (1,0) ≠ 0 := by
        intro hh
        apply hψ
        funext t
        rcases t with ⟨i,j⟩
        fin_cases i <;> fin_cases j
        · exact hdiag.1
        · exact h01
        · exact hh
        · exact hdiag.2
      rw [h01]
      simpa using mul_pos hminus (Complex.normSq_pos.mpr h10)
    · exact add_pos_of_pos_of_nonneg
        (mul_pos hplus (Complex.normSq_pos.mpr h01))
        (mul_nonneg hminus.le (Complex.normSq_nonneg _))
  · have hzw : ψ (0,0) ≠ 0 ∨ ψ (1,1) ≠ 0 := by
      by_cases hh : ψ (0,0) = 0
      · exact Or.inr (fun hj => hdiag ⟨hh,hj⟩)
      · exact Or.inl hh
    have hh := upperBlock_strict_pos (1+u) (1-u) v ha hdet hzw
    have h1 := mul_nonneg hplus.le (Complex.normSq_nonneg (ψ (0,1)))
    have h2 := mul_nonneg hminus.le (Complex.normSq_nonneg (ψ (1,0)))
    linarith

private theorem zero_ne_01 : (0 : Basis) ≠ (0,1) := by decide
private theorem zero_ne_10 : (0 : Basis) ≠ (1,0) := by decide
private theorem one_ne_01 : (1 : Basis) ≠ (0,1) := by decide
private theorem one_ne_10 : (1 : Basis) ≠ (1,0) := by decide

theorem rho_hermitian (p δ v u : ℝ) : hermitian (rho p δ v u) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [rho, Complex.star_def, map_div₀, zero_ne_01, zero_ne_10, one_ne_01, one_ne_10,
      zero_ne_01.symm, zero_ne_10.symm, one_ne_01.symm, one_ne_10.symm]

theorem rho_trace (p δ v u : ℝ) (hp : -1 < p) :
    (∑ i, rho p δ v u i i) = 1 := by
  have hc : (1 : ℂ) + (p : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show (0 : ℝ) < 1+p by linarith))
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [rho, Fin.zero_eta, one_ne_01, one_ne_10, zero_ne_01, zero_ne_10]
  field_simp [hc]
  ring

theorem rho_positiveDefinite (p δ v u : ℝ)
    (hp : -1 < p) (ha : 0 < 1+u) (hdet : v^2 < (1+u)*(1-u))
    (hplus : 0 < p+δ) (hminus : 0 < p-δ) :
    positiveDefinite (rho p δ v u) :=
  ⟨rho_hermitian p δ v u, fun ψ => rho_quadratic_strict_pos p δ v u ψ hp ha hdet hplus hminus⟩

theorem repeatedSpectrumFamily_positiveDefinite {u : ℝ} (h : RepeatedParameter u) :
    positiveDefinite (repeatedSpectrumFamily u) := by
  rcases h with ⟨h0, h1⟩
  apply rho_positiveDefinite <;> try norm_num <;> try linarith
  have hs : 0 < Real.sqrt 3 := by positivity
  have hs2 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := mul_pos (sub_pos.mpr h1) (show 0 < Real.sqrt 3 / 2 + u by positivity)
  nlinarith

theorem simpleSpectrumFamily_positiveDefinite {u : ℝ} (h : SimpleParameter u) :
    positiveDefinite (simpleSpectrumFamily u) := by
  rcases h with ⟨h0, h1⟩
  apply rho_positiveDefinite <;> try norm_num <;> try linarith
  nlinarith [mul_pos (sub_pos.mpr h1) (show (0 : ℝ) < 1/3+u by positivity)]

theorem repeatedSpectrumFamily_density {u : ℝ} (h : RepeatedParameter u) :
    isDensity (repeatedSpectrumFamily u) :=
  ⟨positiveDefinite_positiveSemidefinite (repeatedSpectrumFamily_positiveDefinite h),
    rho_trace (1/4) 0 (1/2) u (by norm_num)⟩

theorem simpleSpectrumFamily_density {u : ℝ} (h : SimpleParameter u) :
    isDensity (simpleSpectrumFamily u) :=
  ⟨positiveDefinite_positiveSemidefinite (simpleSpectrumFamily_positiveDefinite h),
    rho_trace (1/4) (1/8) (1/2) u (by norm_num)⟩

end Vienna08
