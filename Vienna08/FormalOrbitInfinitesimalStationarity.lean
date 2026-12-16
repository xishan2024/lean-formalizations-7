module
public import Vienna08.FormalOrbitFixedVelocities
public import Vienna08.FormalOrbitAlgebraicConstantError
public import Vienna08.OrbitLogarithmicVelocityRigidity
public import Vienna08.FormalOrbitVelocityBaseChange

@[expose] public section
open scoped PowerSeries LaurentSeries RatFunc Differential
namespace Vienna08
attribute [local instance 2000] Ring.toIntAlgebra
variable {K F E : Type*} [Field K] [Field F] [Field E] [CharZero F] [CharZero E]
  [IsAlgClosed K] [Algebra K F] [Algebra F E] [Algebra K E]
  [IsScalarTower K F E]

/-- An actual algebraic orbit satisfying the transported differential
identity has zero first-order motion on a mutually algebraic transcendental
pair. No constant value of the relative derivative along the whole orbit is
assumed. -/
theorem formalOrbit_infinitesimal_stationary
    (D V : Derivation ℤ E E)
    (hconst : ∀ a : E, D a = 0 → a ∈ (algebraMap K E).range)
    {y z : E} (hy : Transcendental F y) (hz : Transcendental F z)
    (hzY : IsAlgebraic (Algebra.adjoin F ({y} : Set E)) z)
    (hyZ : IsAlgebraic (Algebra.adjoin F ({z} : Set E)) y)
    (hfixed : ∀ a : F, V (algebraMap F E a) = 0)
    {Y W Z c : E⟦X⟧} (hW : Y * W = 1)
    (h : formalCoefficientDerivation D Z = formalCoefficientDerivation D Y * W + c)
    (hc : PowerSeries.derivative c = 0)
    (hY : IsAlgebraic (RatFunc E) (Y : E⸨X⸩)) (hZ : IsAlgebraic (RatFunc E) (Z : E⸨X⸩))
    (hy0 : PowerSeries.constantCoeff Y = y)
    (hy1 : PowerSeries.coeff 1 Y = V y) (hz1 : PowerSeries.coeff 1 Z = V z) :
    V y = 0 ∧ V z = 0 := by
  have hyne : y ≠ 0 := fun h0 => hy (by simpa only [h0] using (isAlgebraic_zero : IsAlgebraic F (0:E)))
  obtain ⟨a,ha,_⟩ := formalOrbit_logarithmic_error_descends_algebraic (K:=K) D hconst hW h hc hY hZ
  have hWLa : (Y : E⸨X⸩) * (W : E⸨X⸩) = 1 := by
    rw [← PowerSeries.coe_mul,hW,PowerSeries.coe_one]
  have hWL : (W : E⸨X⸩) = (Y : E⸨X⸩)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hWLa)
  have hla : LaurentSeries.derivative E (Z : E⸨X⸩) -
      LaurentSeries.derivative E (Y : E⸨X⸩) / (Y : E⸨X⸩) =
      ((PowerSeries.map (algebraMap K E) a : E⟦X⟧) : E⸨X⸩) := by
    rw [ha,PowerSeries.coe_sub,PowerSeries.coe_mul,hWL,
      laurentDerivative_coe_powerSeries,laurentDerivative_coe_powerSeries,div_eq_mul_inv]
  obtain ⟨⟨b,hb⟩,⟨d,hd⟩⟩ := formalOrbit_velocities_in_constant_field_baseChange
    (hy0.symm ▸ hyne) hY hZ a hla
  rw [hy0,hy1] at hd
  rw [hz1] at hb
  letI : Differential E := ⟨V⟩
  apply logarithmic_additive_constant_velocity_rigidity hy hz hzY hyZ hfixed
    (a:=algebraMap K F d) (b:=algebraMap K F b)
  · rw [← IsScalarTower.algebraMap_apply]
    exact (div_eq_iff hyne).mp hd
  · rw [← IsScalarTower.algebraMap_apply]
    exact hb

#print axioms formalOrbit_infinitesimal_stationary
end Vienna08
