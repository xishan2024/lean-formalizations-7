module
public import Vienna08.SeparableOrbitDifferential
public import Vienna08.FormalOrbitInfinitesimal

@[expose] public section
open scoped PowerSeries Differential
namespace Vienna08
attribute [local instance 2000] Ring.toIntAlgebra
variable {K E : Type*} [Field K] [Field E]

/-- Coefficientwise differentiation, fixing the auxiliary orbit parameter. -/
noncomputable def formalCoefficientDerivation (D : Derivation ℤ E E) :
    Derivation ℤ E⟦X⟧ E⟦X⟧ := by
  let A : E⟦X⟧ →+ E⟦X⟧ :=
    { toFun := fun f => PowerSeries.mk fun n => D (PowerSeries.coeff n f)
      map_zero' := by apply PowerSeries.ext; simp
      map_add' := by intro a b; apply PowerSeries.ext; simp }
  apply Derivation.mk' A.toIntLinearMap
  intro f g
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (PowerSeries.mk fun n => D (PowerSeries.coeff n (f*g))) =
    PowerSeries.coeff n (f * (PowerSeries.mk fun n => D (PowerSeries.coeff n g)) +
      g * (PowerSeries.mk fun n => D (PowerSeries.coeff n f)))
  simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, map_sum]
  have hswap :
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff x.1 g * D (PowerSeries.coeff x.2 f)) =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff x.2 g * D (PowerSeries.coeff x.1 f) := by
    exact (Finset.Nat.sum_antidiagonal_swap (n:=n)
      (f:=fun x => PowerSeries.coeff x.1 g * D (PowerSeries.coeff x.2 f))).symm
  rw [hswap]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [D.leibniz]
  simp only [smul_eq_mul]

@[simp] theorem coeff_formalCoefficientDerivation (D : Derivation ℤ E E)
    (f : E⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (formalCoefficientDerivation D f) = D (PowerSeries.coeff n f) := by
  change PowerSeries.coeff n (PowerSeries.mk fun k => D (PowerSeries.coeff k f)) = _
  exact PowerSeries.coeff_mk _ _

/-- A differential formal arc extends differentially across a finite separable
coefficient extension, with the formal parameter treated as constant. -/
theorem formal_differential_orbit_lift [CharZero K] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Differential K] [Differential E] [DifferentialAlgebra K E]
    (σ : K →+* E⟦X⟧) (hσ : ∀ a, PowerSeries.constantCoeff (σ a) = algebraMap K E a)
    (hcomm : ∀ a : K, formalCoefficientDerivation Differential.deriv (σ a) = σ a′) :
    ∃ e : E →+* E⟦X⟧, (∀ a : K,e (algebraMap K E a)=σ a) ∧
      (∀ b : E, PowerSeries.constantCoeff (e b)=b) ∧
      ∀ b : E, formalCoefficientDerivation Differential.deriv (e b) = e b′ := by
  obtain ⟨e,h,e0⟩ := formalOrbit_lift_separable σ hσ
  letI : Differential E⟦X⟧ := ⟨formalCoefficientDerivation Differential.deriv⟩
  refine ⟨e,h,e0,fun b => ?_⟩
  apply separable_orbit_differential_compatibility (K:=K) e
  · intro a
    change formalCoefficientDerivation Differential.deriv (e (algebraMap K E a)) =
      e (algebraMap K E a′)
    rw [h,h]
    exact hcomm a
  · exact Algebra.IsSeparable.isSeparable K b

#print axioms formal_differential_orbit_lift
end Vienna08
