module

public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

namespace Vienna08

variable {F : Type*} [Field F]

/-- The mixed logarithmic derivatives agree when two derivations commute.
The statement is also valid at zero, with Lean's totalized division. -/
theorem commuting_logDeriv (D E : Derivation ℤ F F)
    (hc : Function.Commute D E) (y : F) :
    D (E y / y) = E (D y / y) := by
  rw [D.leibniz_div, E.leibniz_div]
  simp only [smul_eq_mul, hc y]
  ring

/-- This is the common reduction at the first transcendental stage of the
manuscript's differential-field arguments. -/
theorem commuting_exact_log_relation (D E : Derivation ℤ F F)
    (hc : Function.Commute D E) {y z : F} (h : D z = D y / y) :
    D (E z - E y / y) = 0 := by
  rw [map_sub, hc z, h, commuting_logDeriv D E hc y, sub_self]

theorem commuting_exact_log_relation_constant {K : Type*} [Field K] [Algebra K F]
    (D E : Derivation ℤ F F) (hc : Function.Commute D E)
    (hconst : ∀ c, D c = 0 → ∃ c₀ : K, algebraMap K F c₀ = c)
    {y z : F} (h : D z = D y / y) :
    ∃ c : K, E z - E y / y = algebraMap K F c := by
  obtain ⟨c,hc'⟩ := hconst _ (commuting_exact_log_relation D E hc h)
  exact ⟨c,hc'.symm⟩

end Vienna08
