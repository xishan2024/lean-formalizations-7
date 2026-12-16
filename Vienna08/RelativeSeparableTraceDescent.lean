module
public import Vienna08.RelativeExactLogTraceDescent

@[expose] public section

open Differential
open scoped BigOperators

namespace Vienna08
set_option maxHeartbeats 1600000

section Finite
variable {B E : Type*} [Field B] [CharZero B] [Field E] [Algebra B E]
variable [Differential B] [Differential E] [DifferentialAlgebra B E]
variable [FiniteDimensional B E]

/-- The trace/norm identity for any finite extension in characteristic zero,
where the proof compares all embeddings in an algebraic closure. -/
theorem separable_trace_norm_relative_identity {y z : E} (hy : y ≠ 0) {a : B}
    (h : z′ - Differential.logDeriv y = algebraMap B E a) :
    (Algebra.trace B E z)′ - Differential.logDeriv (Algebra.norm B y) =
      (Module.finrank B E : B)*a := by
  let N := AlgebraicClosure E
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap B E).injective
  letI : Differential N := differentialAlgebraicExtension E N
  letI : DifferentialAlgebra E N := differentialAlgebra_of_algebraicExtension
  letI : DifferentialAlgebra B N := ⟨fun x => by
    rw [IsScalarTower.algebraMap_apply B E N,DifferentialAlgebra.deriv_algebraMap,
      DifferentialAlgebra.deriv_algebraMap,← IsScalarTower.algebraMap_apply]⟩
  classical
  apply (algebraMap B N).injective
  rw [map_sub,map_mul,← DifferentialAlgebra.deriv_algebraMap,
    trace_eq_sum_embeddings (E := N),map_sum]
  have hnorm : algebraMap B N (Differential.logDeriv (Algebra.norm B y)) =
      ∑ σ : E →ₐ[B] N, Differential.logDeriv (σ y) := by
    unfold Differential.logDeriv at ⊢
    rw [map_div₀,← DifferentialAlgebra.deriv_algebraMap,Algebra.norm_eq_prod_embeddings B N]
    exact logDeriv_prod _ _ _ (fun σ _ => (map_ne_zero σ).mpr hy)
  rw [hnorm,← Finset.sum_sub_distrib]
  have hσ (σ : E →ₐ[B] N) : (σ z)′ - Differential.logDeriv (σ y)=algebraMap B N a := by
    have hσD (w : E) : σ (w′)=(σ w)′ :=
      algHom_deriv σ σ.injective w (Algebra.IsSeparable.isSeparable B w)
    have he := congrArg σ h
    simpa only [Differential.logDeriv,map_div₀,map_sub,hσD,AlgHom.commutes] using he
  simp only [hσ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,AlgHom.card B E N,map_natCast]

end Finite

section Descent
variable {F B E : Type*} [Field F] [CharZero F] [Field B] [CharZero B] [Field E]
variable [Algebra F E] [Algebra B E] [Differential B] [Differential E] [DifferentialAlgebra B E]
variable [FiniteDimensional B E]

theorem separable_trace_norm_corrections_algebraic {t y z : E} (ht : t′ ≠ 0)
    (hA : ∀ w : E, IsAlgebraic (Algebra.adjoin F ({t} : Set E)) w)
    (hc : ∀ c : F, ((algebraMap F E) c)′ = 0)
    (hy : y ≠ 0) {a : B} (he : z′-Differential.logDeriv y = algebraMap B E a) :
    let m := Module.finrank B E
    IsAlgebraic F ((m:E)*z-algebraMap B E (Algebra.trace B E z)) ∧
      IsAlgebraic F (y^m/algebraMap B E (Algebra.norm B y)) := by
  let m := Module.finrank B E
  let Z := (m:E)*z - algebraMap B E (Algebra.trace B E z)
  let Y := y^m / algebraMap B E (Algebra.norm B y)
  have hn : algebraMap B E (Algebra.norm B y) ≠ 0 :=
    (map_ne_zero (algebraMap B E)).mpr (Algebra.norm_ne_zero_iff.mpr hy)
  have htrace := congrArg (algebraMap B E) (separable_trace_norm_relative_identity hy he)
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

end Descent

end Vienna08
