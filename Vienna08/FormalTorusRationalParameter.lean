module
public import Vienna08.FormalTorusFirstCoefficient
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section
open scoped PowerSeries LaurentSeries RatFunc
namespace Vienna08
variable (E : Type*) [Field E]

theorem formal_onePlusX_isUnit : IsUnit ((1 : E⟦X⟧) + PowerSeries.X) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp

noncomputable def formal_torus_parameter : (E⟦X⟧)ˣ := (formal_onePlusX_isUnit E).unit

@[simp] theorem formal_torus_parameter_value :
    (formal_torus_parameter E : E⟦X⟧) = 1+PowerSeries.X :=
  (formal_onePlusX_isUnit E).unit_spec

theorem formal_torus_parameter_zpow_coeff (n : ℤ) :
    PowerSeries.coeff 1 (↑((formal_torus_parameter E)^n) : E⟦X⟧) = (n:E) := by
  rw [formal_centered_unit_zpow_coeff]
  · simp [PowerSeries.coeff_one_X, PowerSeries.coeff_one]
  · simp

/-- The same parameter is rational as a Laurent germ, and every integer
power of the genuine formal unit is in that rational chart. -/
theorem formal_torus_parameter_zpow_rational (n : ℤ) :
    ∃ q : RatFunc E, (q : E⸨X⸩) =
      ((↑((formal_torus_parameter E)^n) : E⟦X⟧) : E⸨X⸩) := by
  let j : RatFunc E →+* E⸨X⸩ := algebraMap _ _
  let k : E⟦X⟧ →+* E⸨X⸩ := algebraMap _ _
  let r : RatFunc E := 1+RatFunc.X
  have hr : j r = k (formal_torus_parameter E) := by
    rw [formal_torus_parameter_value]
    change j (1+RatFunc.X) = k (1+PowerSeries.X)
    rw [map_add,map_add,map_one,map_one]
    have hJ : j RatFunc.X = HahnSeries.single 1 1 := RatFunc.coe_X
    have hK : k PowerSeries.X = HahnSeries.single 1 1 := PowerSeries.coe_X
    rw [hJ,hK]
  have h0 : r ≠ 0 := by
    intro he
    have h1 := hr
    rw [he,map_zero,formal_torus_parameter_value] at h1
    have h2 : (1 : E⟦X⟧)+PowerSeries.X = 0 := by
      apply IsFractionRing.injective E⟦X⟧ E⸨X⸩
      rw [map_zero]
      exact h1.symm
    have h3 := congrArg (PowerSeries.constantCoeff (R:=E)) h2
    simpa using h3
  let R := Units.mk0 r h0
  have hU : Units.map j.toMonoidHom R = Units.map k.toMonoidHom (formal_torus_parameter E) :=
    Units.ext hr
  refine ⟨(↑(R^n) : RatFunc E),?_⟩
  have H := congrArg (fun v : (E⸨X⸩)ˣ => (↑(v^n) : E⸨X⸩)) hU
  rw [← map_zpow,← map_zpow] at H
  change j (↑(R^n) : RatFunc E) = k (↑((formal_torus_parameter E)^n) : E⟦X⟧)
  exact H

#print axioms formal_torus_parameter_zpow_coeff
#print axioms formal_torus_parameter_zpow_rational
end Vienna08
