module
public import Vienna08.ClosedLiouvillianTower
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

open Differential
open scoped BigOperators

namespace Vienna08
set_option maxHeartbeats 1400000

section TrdegOne
variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E] [Differential E]

/-- An exact differential equaling a logarithmic differential on a
one-variable algebraic function field forces both functions to be
algebraic over the constants. This does not assume a rational curve. -/
theorem relative_exact_log_both_algebraic {t y z : E}
    (ht : t′ ≠ 0)
    (hA : ∀ w : E, IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w)
    (hc : ∀ c : F, ((algebraMap F E) c)′ = 0)
    (hlog : z′ = y′/y) : IsAlgebraic F y ∧ IsAlgebraic F z := by
  have hy : IsAlgebraic F y := by
    by_contra h
    have hT : Transcendental F y := h
    have hd := nonconstant_deriv_ne_of_algebraic_over_moving ht hT (hA y) hc
    exact (logDerivative_not_algebraic_over_parameter hT hd hc hlog)
      (isAlgebraic_ratFunc_of_adjoin hT
        (IntermediateField.isAlgebraic_adjoin_iff.mpr (isAlgebraic_transfer_singleton hT (hA y) (hA z))))
  refine ⟨hy,?_⟩
  by_contra hn
  have hd := nonconstant_deriv_ne_of_algebraic_over_moving ht (show Transcendental F z from hn) (hA z) hc
  rw [hlog,algebraic_deriv_zero_of_const_coeffs hy hc,zero_div] at hd
  exact hd rfl

/-- Descended trace and norm can be compared under a semilinear
coefficient automorphism commuting with the relative curve derivation. -/
theorem relative_exact_log_automorphism_corrections {t y z a : E}
    (ht : t′ ≠ 0)
    (hA : ∀ w : E, IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w)
    (hc : ∀ c : F, ((algebraMap F E) c)′ = 0)
    (hy : y ≠ 0) (h : z′-Differential.logDeriv y=a)
    (σ : E ≃+* E) (hD : ∀ x : E, σ x′ = (σ x)′) (ha : σ a=a) :
    IsAlgebraic F (σ z-z) ∧ IsAlgebraic F (σ y/y) := by
  have hh := congrArg σ h
  have hlog (x : E) : σ (Differential.logDeriv x)=Differential.logDeriv (σ x) := by
    unfold Differential.logDeriv
    rw [map_div₀,hD]
  rw [map_sub,hD,hlog,ha] at hh
  have he : (σ z-z)′=(σ y/y)′/(σ y/y) := by
    change (σ z-z)′ = Differential.logDeriv (σ y/y)
    rw [map_sub,Differential.logDeriv_div _ _ ((map_ne_zero σ).mpr hy) hy]
    linear_combination hh-h
  exact (relative_exact_log_both_algebraic ht hA hc he).symm

end TrdegOne

section Galois
variable {B E : Type*} [Field B] [CharZero B] [Field E] [Algebra B E]
variable [Differential B] [Differential E] [DifferentialAlgebra B E]
variable [FiniteDimensional B E] [IsGalois B E]

theorem galois_deriv_trace_exact (z : E) :
    algebraMap B E (Algebra.trace B E z)′ =
      ∑ σ : E ≃ₐ[B] E, (σ z)′ := by
  rw [← DifferentialAlgebra.deriv_algebraMap,trace_eq_sum_automorphisms]
  exact map_sum _ _ _

/-- Trace and norm remove a finite Galois extension from an inhomogeneous
relative exact/logarithmic differential identity. -/
theorem galois_trace_norm_relative_identity {y z : E} (hy : y ≠ 0) {a : B}
    (h : z′ - Differential.logDeriv y = algebraMap B E a) :
    (Algebra.trace B E z)′ - Differential.logDeriv (Algebra.norm B y) =
      (Fintype.card (E ≃ₐ[B] E) : B)*a := by
  apply (algebraMap B E).injective
  rw [map_sub,map_mul,galois_deriv_trace_exact,galois_logDeriv_norm y hy,← Finset.sum_sub_distrib]
  have hσ (σ : E ≃ₐ[B] E) : (σ z)′-Differential.logDeriv (σ y)=algebraMap B E a := by
    have he := congrArg σ h
    have hd (x : E) : σ (x′)=(σ x)′ :=
      algEquiv_deriv σ x (Algebra.IsSeparable.isSeparable B x)
    simpa only [map_sub,Differential.logDeriv,map_div₀,hd,AlgEquiv.commutes] using he
  simp only [hσ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,map_natCast]

end Galois

section DescentConstants
variable {F B E : Type*} [Field F] [CharZero F] [Field B] [CharZero B] [Field E]
variable [Algebra F B] [Algebra B E] [Algebra F E] [IsScalarTower F B E]
variable [Differential B] [Differential E] [DifferentialAlgebra B E]
variable [FiniteDimensional B E] [IsGalois B E]

/-- The trace/norm corrections themselves lie over the constant field.
This is the algebraic subtraction step in fixed-curve descent. -/
theorem galois_trace_norm_corrections_algebraic {t y z : E} (ht : t′ ≠ 0)
    (hA : ∀ w : E, IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w)
    (hc : ∀ c : F, ((algebraMap F E) c)′ = 0)
    (hy : y ≠ 0) {a : B} (he : z′-Differential.logDeriv y = algebraMap B E a) :
    let m := Fintype.card (E ≃ₐ[B] E)
    IsAlgebraic F ((m:E)*z-algebraMap B E (Algebra.trace B E z)) ∧
      IsAlgebraic F (y^m/algebraMap B E (Algebra.norm B y)) := by
  let m := Fintype.card (E ≃ₐ[B] E)
  let Z := (m:E)*z - algebraMap B E (Algebra.trace B E z)
  let Y := y^m / algebraMap B E (Algebra.norm B y)
  have hn : algebraMap B E (Algebra.norm B y) ≠ 0 :=
    (map_ne_zero (algebraMap B E)).mpr (Algebra.norm_ne_zero_iff.mpr hy)
  have htrace := congrArg (algebraMap B E) (galois_trace_norm_relative_identity hy he)
  rw [map_sub,map_mul,map_natCast,← DifferentialAlgebra.deriv_algebraMap] at htrace
  have hnorm : algebraMap B E (Differential.logDeriv (Algebra.norm B y)) =
       Differential.logDeriv (algebraMap B E (Algebra.norm B y)) := by
    simp only [Differential.logDeriv,map_div₀,DifferentialAlgebra.deriv_algebraMap]
  rw [hnorm] at htrace
  have hY : Differential.logDeriv Y =
      (m:E)*Differential.logDeriv y-Differential.logDeriv (algebraMap B E (Algebra.norm B y)) := by
    unfold Y
    rw [Differential.logDeriv_div _ _ (pow_ne_zero _ hy) hn,Differential.logDeriv_pow]
  have hZ : Z′ = (m:E)*z′-(algebraMap B E (Algebra.trace B E z))′ := by
    unfold Z
    rw [map_sub,Derivation.leibniz,Derivation.map_natCast,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  have h : Z′ = Y′/Y := by
    change Z′ = Differential.logDeriv Y
    rw [hY,hZ]
    change (algebraMap B E (Algebra.trace B E z))′ -
      Differential.logDeriv (algebraMap B E (Algebra.norm B y)) =
        (m:E)*algebraMap B E a at htrace
    linear_combination (m:E)*he-htrace
  exact (relative_exact_log_both_algebraic ht hA hc h).symm

end DescentConstants

end Vienna08
