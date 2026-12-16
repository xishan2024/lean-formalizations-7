module
public import Vienna08.FormalDifferentialAlgebraicArc
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section
open scoped PowerSeries
namespace Vienna08
variable {E : Type*} [Field E]

/-- Coefficientwise differential equilibrium and differentiation along the
orbit parameter commute on the whole power-series ring. -/
theorem formalCoefficientDerivation_commutes_parameter
    (D : Derivation ℤ E E) (f : E⟦X⟧) :
    formalCoefficientDerivation D (PowerSeries.derivative f) =
      PowerSeries.derivative (formalCoefficientDerivation D f) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_formalCoefficientDerivation,PowerSeries.coeff_derivative,
    PowerSeries.coeff_derivative,coeff_formalCoefficientDerivation, D.leibniz]
  have hcast : D ((n : E) + 1) = 0 := by rw [map_add,D.map_natCast,D.map_one_eq_zero,add_zero]
  simp only [hcast, smul_eq_mul, mul_zero, zero_add]
  exact mul_comm _ _

@[simp] theorem formalCoefficientDerivation_orbit_X (D : Derivation ℤ E E) :
    formalCoefficientDerivation D PowerSeries.X = 0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_formalCoefficientDerivation,PowerSeries.coeff_X,map_zero]
  split <;> simp

 
/-- Differentiating an inhomogeneous logarithmic identity along an auxiliary
orbit gives an error in the absolute constant field, provided the inhomogeneous
term is fixed and the two derivations commute at the ordinates. -/
theorem relative_logarithmic_error_is_absolute_constant
    (D V : Derivation ℤ E E) {y z c : E} (hy : y ≠ 0)
    (h : D z = D y / y + c) (hc : V c = 0)
    (hY : D (V y) = V (D y)) (hZ : D (V z) = V (D z)) :
    D (V z - V y / y) = 0 := by
  rw [map_sub,hZ,h,map_add,hc,add_zero,V.leibniz_div,D.leibniz_div,hY]
  field_simp [hy]
  ring

section UnitIdentity
variable {R : Type*} [CommRing R]

theorem formal_orbit_derivation_invertible (D : Derivation ℤ R R) {y w : R}
    (hw : y*w = 1) : D w = -(D y) * w^2 := by
  have hd : D (y*w) = 0 := by rw [hw,D.map_one_eq_zero]
  rw [D.leibniz,smul_eq_mul,smul_eq_mul] at hd
  calc
    D w = (y*w) * D w := by rw [hw,one_mul]
    _ = (y * D w) * w := by ring
    _ = -(w * D y) * w := by rw [eq_neg_of_add_eq_zero_left hd]
    _ = -(D y) * w^2 := by ring

/-- Ring-level version using a genuine inverse; in particular applicable to
formal power series centered at a nonzero ordinate. -/
theorem relative_logarithmic_error_unit_is_absolute_constant
    (D V : Derivation ℤ R R) {y w z c : R} (hw : y*w = 1)
    (h : D z = (D y)*w + c) (hc : V c = 0)
    (hY : D (V y) = V (D y)) (hZ : D (V z) = V (D z)) :
    D (V z - (V y)*w) = 0 := by
  rw [map_sub,hZ,h,map_add,hc,add_zero,V.leibniz,D.leibniz,hY,
    formal_orbit_derivation_invertible D hw,formal_orbit_derivation_invertible V hw]
  simp only [smul_eq_mul]
  ring
end UnitIdentity

attribute [local instance 2000] Ring.toIntAlgebra

/-- The orbit's logarithmic error is constant coefficient by coefficient in
the absolute differential structure. No identification of the constants
with the original coefficient field is asserted. -/
theorem formalOrbit_logarithmic_error_constant_coeffs
    (D : Derivation ℤ E E) {Y W Z C : E⟦X⟧} (hW : Y*W = 1)
    (h : formalCoefficientDerivation D Z = formalCoefficientDerivation D Y * W + C)
    (hC : PowerSeries.derivative C = 0) (n : ℕ) :
    D (PowerSeries.coeff n (PowerSeries.derivative Z - PowerSeries.derivative Y * W)) = 0 := by
  let V : Derivation ℤ E⟦X⟧ E⟦X⟧ := (PowerSeries.derivative (R:=E)).restrictScalars ℤ
  have hv (f : E⟦X⟧) : V f = PowerSeries.derivative f := rfl
  have hm (f : E⟦X⟧) : formalCoefficientDerivation D (V f) = V (formalCoefficientDerivation D f) := by
    rw [hv,hv]
    exact formalCoefficientDerivation_commutes_parameter D f
  have h0 := relative_logarithmic_error_unit_is_absolute_constant
    (formalCoefficientDerivation D) V hW h (hC : V C = 0) (hm Y) (hm Z)
  simpa only [hv,coeff_formalCoefficientDerivation,map_zero] using
    congrArg (PowerSeries.coeff (R:=E) n) h0

#print axioms formalCoefficientDerivation_commutes_parameter
#print axioms relative_logarithmic_error_is_absolute_constant
#print axioms relative_logarithmic_error_unit_is_absolute_constant
#print axioms formalOrbit_logarithmic_error_constant_coeffs
end Vienna08
