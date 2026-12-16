module
public import Vienna08.FormalOrbitFixedVelocities
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
open scoped LaurentSeries PowerSeries RatFunc
namespace Vienna08

variable {K E : Type*} [Field K] [Field E] [CharZero E] [Algebra K E] [IsAlgClosed K]

/-- The coefficient field of the branch need not itself be algebraically
closed: transport just the one-parameter charts to the algebraic closure
and descend the resulting two constants by injectivity. -/
theorem formalOrbit_velocities_in_constant_field_baseChange
    {Y Z : E⟦X⟧} (hy0 : PowerSeries.constantCoeff Y ≠ 0)
    (hY : IsAlgebraic (RatFunc E) (Y : E⸨X⸩))
    (hZ : IsAlgebraic (RatFunc E) (Z : E⸨X⸩))
    (a : K⟦X⟧)
    (h : LaurentSeries.derivative E (Z : E⸨X⸩) -
      LaurentSeries.derivative E (Y : E⸨X⸩) / (Y : E⸨X⸩) =
      ((PowerSeries.map (algebraMap K E) a : E⟦X⟧) : E⸨X⸩)) :
    (∃ b : K, PowerSeries.coeff 1 Z = algebraMap K E b) ∧
    (∃ b : K, PowerSeries.coeff 1 Y / PowerSeries.constantCoeff Y = algebraMap K E b) := by
  let H := AlgebraicClosure E
  let i : E →+* H := algebraMap E H
  letI : Algebra K H := (i.comp (algebraMap K E)).toAlgebra
  have hi : (algebraMap K H) = i.comp (algebraMap K E) := rfl
  let YH := PowerSeries.map i Y
  let ZH := PowerSeries.map i Z
  have hyH : PowerSeries.constantCoeff YH ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,show PowerSeries.coeff 0 YH =
      i (PowerSeries.coeff 0 Y) from PowerSeries.coeff_map i 0 Y,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero i).mpr hy0
  have hYH : IsAlgebraic (RatFunc H) (YH : H⸨X⸩) := by
    simpa only [laurentCoefficientMap_powerSeries] using laurentCoefficientMap_isAlgebraic i hY
  have hZH : IsAlgebraic (RatFunc H) (ZH : H⸨X⸩) := by
    simpa only [laurentCoefficientMap_powerSeries] using laurentCoefficientMap_isAlgebraic i hZ
  have hH := congrArg (laurentCoefficientMap i) h
  simp only [map_sub,map_div₀,laurentCoefficientMap_derivative,laurentCoefficientMap_powerSeries] at hH
  have ha : PowerSeries.map i (PowerSeries.map (algebraMap K E) a) = PowerSeries.map (algebraMap K H) a := by
    rw [hi,PowerSeries.map_comp]
    rfl
  rw [ha] at hH
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := formalOrbit_velocities_in_constant_field (K:=K) (E:=H) hyH hYH hZH a hH
  refine ⟨⟨b,i.injective ?_⟩,⟨c,i.injective ?_⟩⟩
  · simpa only [ZH,PowerSeries.coeff_map,hi,RingHom.comp_apply] using hb
  · simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa only [YH,← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
      map_div₀,hi,RingHom.comp_apply] using hc

#print axioms formalOrbit_velocities_in_constant_field_baseChange
end Vienna08
