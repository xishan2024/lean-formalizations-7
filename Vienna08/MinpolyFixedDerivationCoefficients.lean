module
public import Vienna08.AlgebraicDifferentialExtension
public import Vienna08.RelativeDerivationsSeparate

@[expose] public section
open Polynomial
open scoped Differential
namespace Vienna08

variable {L H : Type*} [Field L] [Field H] [Algebra L H]
  [Differential L] [Differential H] [DifferentialAlgebra L H]

/-- When a derivation kills an algebraic element, it kills every
coefficient of the actual minimal monic polynomial of that element. -/
theorem minpoly_coeff_deriv_zero_of_fixed {y : H} (hy : IsAlgebraic L y) (hd : y′=0) (n : ℕ) :
    ((minpoly L y).coeff n)′=0 := by
  let p := minpoly L y
  let q := Differential.mapCoeffs p
  have hp : Polynomial.aeval y p = 0 := minpoly.aeval L y
  have hq := Differential.deriv_aeval_eq y p
  rw [hp,map_zero,hd,mul_zero,add_zero] at hq
  have hq0 : q=0 := by
    by_contra hqn
    have hdiv : p ∣ q := minpoly.dvd L y hq.symm
    have hdeg : p.natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd hdiv hqn
    have htop : q.coeff q.natDegree = 0 := by
      change (p.coeff q.natDegree)′ = 0
      rcases eq_or_lt_of_le hdeg with he | hl
      · rw [← he,← leadingCoeff,show p.Monic from minpoly.monic hy.isIntegral]
        exact Derivation.map_one_eq_zero Differential.deriv
      · rw [coeff_eq_zero_of_natDegree_lt hl,map_zero]
    exact (leadingCoeff_ne_zero.mpr hqn) htop
  change q.coeff n=0
  rw [hq0,coeff_zero]

#print axioms minpoly_coeff_deriv_zero_of_fixed
end Vienna08
