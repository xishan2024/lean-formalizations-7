module
public import Vienna08.RepeatedCoverPoleEvaluation
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

open Polynomial

namespace Vienna08

variable {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]

/-- The formal simple-spectrum pole above w=0, z=κ=1/10. Its two
logarithm values have a ratio transcendental over the constants. -/
theorem simplePoleAtPositiveKappa {u s : F} (hu : Transcendental K u)
    (h : (5/4)*s^2-u*(10/9)*s+(1/9-1/4)=0) :
    s≠0 ∧ s≠1 ∧ s≠ -1 ∧ Transcendental K (((1+s)/(1-s))^2) := by
  have hs0 : s≠0 := by intro he; rw [he] at h; norm_num at h
  have un (c : K) : u ≠ algebraMap K F c := by
    intro he; exact hu (he.symm ▸ isAlgebraic_algebraMap c)
  have hs1 : s≠1 := by
    intro hs
    apply un (1:K)
    rw [hs] at h
    simp only [map_one]
    linear_combination -(9/10 : F)*h
  have hsm : s≠ -1 := by
    intro hs
    apply un (-1:K)
    rw [hs] at h
    simp only [map_neg,map_one]
    linear_combination (9/10 : F)*h
  have hsT : Transcendental K s := by
    intro hA
    apply hu
    have hc (c : K) : IsAlgebraic K (algebraMap K F c) := isAlgebraic_algebraMap c
    have hn : (10/9:F)*s≠0 := mul_ne_zero (by norm_num) hs0
    have he : u=((5/4)*s^2+(1/9-1/4))/((10/9)*s) := by
      apply (eq_div_iff hn).2
      linear_combination -h
    rw [he,div_eq_mul_inv]
    simpa only [map_div₀,map_ofNat,map_one,map_sub] using
      (((hc (5/4)).mul (hA.pow 2)).add (hc (1/9-1/4))).mul (((hc (10/9)).mul hA).inv)
  refine ⟨hs0,hs1,hsm,?_⟩
  apply Transcendental.pow _ (by decide : 0 < (2:ℕ))
  intro hA
  let y := (1+s)/(1-s)
  have hden : 1-s≠0 := sub_ne_zero.mpr hs1.symm
  have hy : y+1≠0 := by
    intro he
    dsimp [y] at he
    field_simp [hden] at he
    norm_num at he
  apply hsT
  have he : s=(y-1)/(y+1) := by
    dsimp [y]
    field_simp [hden,hy]
    ring
  rw [he,div_eq_mul_inv]
  exact (hA.sub isAlgebraic_one).mul (hA.add isAlgebraic_one).inv

theorem simplePoleAtPositiveKappa_exists [IsAlgClosed F] {u : F} (hu : Transcendental K u) :
    ∃ s : F, (5/4)*s^2-u*(10/9)*s+(1/9-1/4)=0 ∧ s≠0 ∧ s≠1 ∧ s≠ -1 ∧
      Transcendental K (((1+s)/(1-s))^2) := by
  have hA : (5/4 : F) ≠ 0 := by norm_num
  have hs : ∃ s : F, discrim (5/4) (-u*(10/9)) (1/9-1/4) = s*s := by
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (5/4) (-u*(10/9)) (1/9-1/4)) (n := 2) (by decide)
    exact ⟨s,by simpa only [pow_two] using hs.symm⟩
  obtain ⟨t,ht⟩ := exists_quadratic_eq_zero hA hs
  have h : (5/4)*t^2-u*(10/9)*t+(1/9-1/4)=0 := by linear_combination ht
  exact ⟨t,h,simplePoleAtPositiveKappa hu h⟩

end Vienna08
