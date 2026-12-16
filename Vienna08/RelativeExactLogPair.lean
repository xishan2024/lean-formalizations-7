module
public import Vienna08.RelativeExactLogTraceDescent

@[expose] public section
open Differential
namespace Vienna08

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E] [Differential E]

/-- Exact/log rigidity does not require the full ambient differential field
to be one-dimensional. Only the two actual ordinates need be algebraic over
the one-parameter subfield. -/
theorem relative_exact_log_pair_algebraic {t y z : E}
    (ht : t′ ≠ 0)
    (hyA : IsAlgebraic (Algebra.adjoin F ({t} : Set E)) y)
    (hzA : IsAlgebraic (Algebra.adjoin F ({t} : Set E)) z)
    (hc : ∀ c : F, ((algebraMap F E) c)′ = 0)
    (hlog : z′ = y′/y) : IsAlgebraic F y ∧ IsAlgebraic F z := by
  have hy : IsAlgebraic F y := by
    by_contra h
    have hT : Transcendental F y := h
    have hd := nonconstant_deriv_ne_of_algebraic_over_moving ht hT hyA hc
    exact (logDerivative_not_algebraic_over_parameter hT hd hc hlog)
      (isAlgebraic_ratFunc_of_adjoin hT
        (IntermediateField.isAlgebraic_adjoin_iff.mpr (isAlgebraic_transfer_singleton hT hyA hzA)))
  refine ⟨hy,?_⟩
  by_contra hn
  have hd := nonconstant_deriv_ne_of_algebraic_over_moving ht (show Transcendental F z from hn) hzA hc
  rw [hlog,algebraic_deriv_zero_of_const_coeffs hy hc,zero_div] at hd
  exact hd rfl

/-- Relative obstruction with only the correction pair algebraic in the
parameter, not the ambient field or unrelated coordinates. -/
theorem relative_exact_log_pair_corrections {t y z a : E}
    (ht : t′ ≠ 0) (hc : ∀ c : F, ((algebraMap F E) c)′ = 0)
    (hy : y ≠ 0) (h : z′-Differential.logDeriv y=a)
    (σ : E ≃+* E) (hD : ∀ x : E, σ x′ = (σ x)′) (ha : σ a=a)
    (hYa : IsAlgebraic (Algebra.adjoin F ({t} : Set E)) (σ y/y))
    (hZa : IsAlgebraic (Algebra.adjoin F ({t} : Set E)) (σ z-z)) :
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
  exact (relative_exact_log_pair_algebraic ht hYa hZa hc he).symm

#print axioms relative_exact_log_pair_corrections
end Vienna08
