module
public import Mathlib.FieldTheory.Differential.Basic

@[expose] public section
open Differential Polynomial
namespace Vienna08
set_option maxHeartbeats 900000

/-- An algebraic adjunction cannot add a primitive of a base-field element.
The proof is coefficient descent on the monic minimal polynomial, so it
does not need a finite-dimensional hypothesis on the entire extension. -/
theorem algebraicPrimitive_descends {F E : Type*} [Field F] [Field E] [CharZero F]
    [Differential F] [Differential E] [Algebra F E] [DifferentialAlgebra F E]
    {z : E} (hz : IsAlgebraic F z) {a : F} (h : z′ = algebraMap F E a) :
    ∃ w : F, w′ = a := by
  let P := minpoly F z
  let n := P.natDegree
  have hI : IsIntegral F z := hz.isIntegral
  have hm : P.Monic := minpoly.monic hI
  have hP : P ≠ 0 := hm.ne_zero
  have hn : n ≠ 0 := (minpoly.irreducible hI).natDegree_pos.ne'
  let Q := Differential.mapCoeffs P + Polynomial.C a * P.derivative
  have hQz : Polynomial.aeval z Q = 0 := by
    have hD := deriv_aeval_eq z P
    rw [show Polynomial.aeval z P = 0 from minpoly.aeval F z, Derivation.map_zero, h] at hD
    simp only [Q,map_add,map_mul,aeval_C]
    rw [mul_comm (algebraMap F E a)]
    exact hD.symm
  have hdeg : Q.degree < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    have hd : P.coeff (j+1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j+1)
    have hdQ : (P.derivative).coeff j = 0 := by
      rw [Polynomial.coeff_derivative,hd,zero_mul]
    have hC : (Differential.mapCoeffs P).coeff j = 0 := by
      rw [Differential.coeff_mapCoeffs]
      rcases eq_or_lt_of_le hj with hEq|hlt
      · rw [← hEq,hm.coeff_natDegree,Derivation.map_one_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,Derivation.map_zero]
    simp [Q,Polynomial.coeff_C_mul,hdQ,hC]
  have hzero : Q = 0 := by
    by_contra hQ
    have hdvd : P ∣ Q := minpoly.dvd F z hQz
    exact (not_lt_of_ge (Polynomial.degree_le_of_dvd hdvd hQ)) hdeg
  have hlast := congrArg (fun f : F[X] => f.coeff (n-1)) hzero
  change (Differential.mapCoeffs P + Polynomial.C a * P.derivative).coeff (n-1) = 0 at hlast
  rw [Polynomial.coeff_add,Differential.coeff_mapCoeffs,Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative, show n-1+1=n by omega, show P.coeff n = 1 from hm.coeff_natDegree,
    one_mul] at hlast
  have hncast : ((n-1 : ℕ) : F)+1 = (n : F) := by
    exact_mod_cast (show n-1+1=n by omega)
  rw [hncast] at hlast
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨(-P.coeff (n-1))/(n : F),?_⟩
  rw [Derivation.leibniz_div_const _ _ _ (Derivation.map_natCast _ _),
    smul_eq_mul, Derivation.map_neg, ← div_eq_inv_mul]
  apply (div_eq_iff hnF).mpr
  linear_combination -hlast

end Vienna08
