module
public import Vienna08.FormalSeriesRatFuncDescent
public import Vienna08.RationalLaurentDerivative
public import Vienna08.OptimizerLiouvillianBase

@[expose] public section
open scoped PowerSeries LaurentSeries RatFunc Differential
namespace Vienna08
attribute [local instance 2000] Ring.toIntAlgebra
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]

/-- The coefficientwise algebraic closure of the rational orbit chart is
stable under actual differentiation with respect to its parameter. -/
theorem algebraic_series_parameter_derivative (f : E⟦X⟧)
    (h : IsAlgebraic (RatFunc E) (f : E⸨X⸩)) :
    IsAlgebraic (RatFunc E) ((PowerSeries.derivative f : E⟦X⟧) : E⸨X⸩) := by
  let d : Derivation ℤ E⸨X⸩ E⸨X⸩ := Derivation.mk'
    (LaurentSeries.derivative E).toAddMonoidHom.toIntLinearMap
    (fun a b => laurentDerivative_mul a b)
  letI : Differential (RatFunc E) := ⟨rationalParamDerivation E⟩
  letI : Differential E⸨X⸩ := ⟨d⟩
  letI : DifferentialAlgebra (RatFunc E) E⸨X⸩ :=
    ⟨fun q => (rationalParamDerivation_chart q).symm⟩
  have hd := isAlgebraic_deriv h
  change IsAlgebraic (RatFunc E) (LaurentSeries.derivative E (f : E⸨X⸩)) at hd
  rwa [laurentDerivative_coe_powerSeries] at hd

/-- Under actual algebraicity of the branch coordinates, their logarithmic
error has a germ algebraic over the rational parameter with coefficients
in the smaller field of absolute constants. -/
theorem formalOrbit_logarithmic_error_descends_algebraic
    (D : Derivation ℤ E E)
    (hconst : ∀ a : E, D a = 0 → a ∈ (algebraMap K E).range)
    {Y W Z c : E⟦X⟧} (hW : Y*W = 1)
    (h : formalCoefficientDerivation D Z = formalCoefficientDerivation D Y * W + c)
    (hc : PowerSeries.derivative c = 0)
    (hY : IsAlgebraic (RatFunc E) (Y : E⸨X⸩))
    (hZ : IsAlgebraic (RatFunc E) (Z : E⸨X⸩)) :
    ∃ g : K⟦X⟧, PowerSeries.map (algebraMap K E) g =
      PowerSeries.derivative Z - PowerSeries.derivative Y * W ∧
      IsAlgebraic (RatFunc K) (g : K⸨X⸩) := by
  obtain ⟨g,hg⟩ := formalOrbit_logarithmic_error_descends (C:=K) (E:=E) D hconst hW h hc
  refine ⟨g,hg,formalSeries_ratFunc_algebraicity_descends (E:=E) (K:=K) g ?_⟩
  have hmult : (Y : E⸨X⸩) * (W : E⸨X⸩) = 1 := by
    rw [← PowerSeries.coe_mul,hW,PowerSeries.coe_one]
  have hW' : (W : E⸨X⸩) = (Y : E⸨X⸩)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hmult)
  rw [hg,PowerSeries.coe_sub,PowerSeries.coe_mul,hW']
  exact (algebraic_series_parameter_derivative Z hZ).sub
    ((algebraic_series_parameter_derivative Y hY).mul hY.inv)

#print axioms formalOrbit_logarithmic_error_descends_algebraic
end Vienna08
