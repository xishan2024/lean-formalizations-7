module
public import Vienna08.FormalMatrixFirstOrder
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section
open scoped PowerSeries
namespace Vienna08

variable {E : Type*} [Field E]

/-- The first coefficient of a centered formal ring arc is a derivation
on the actual field; constants fixed by the arc are killed. -/
noncomputable def formalFirstCoefficientDerivation
    (a : E →+* E⟦X⟧) (ha : ∀ x, PowerSeries.constantCoeff (a x)=x) :
    Derivation ℤ E E where
  toFun x := PowerSeries.coeff 1 (a x)
  map_add' x y := by simp
  map_smul' n x := by
    change PowerSeries.coeff 1 (a (n • x)) = n • PowerSeries.coeff 1 (a x)
    rw [map_zsmul,map_zsmul]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change PowerSeries.coeff 1 (a (x*y)) = _
    rw [map_mul,PowerSeries.coeff_one_mul,ha,ha]
    simp only [smul_eq_mul]
    change PowerSeries.coeff 1 (a x)*y + PowerSeries.coeff 1 (a y)*x =
      x*PowerSeries.coeff 1 (a y)+y*PowerSeries.coeff 1 (a x)
    ring

@[simp] theorem formalFirstCoefficientDerivation_apply
    (a : E →+* E⟦X⟧) (ha : ∀ x, PowerSeries.constantCoeff (a x)=x) (x : E) :
    formalFirstCoefficientDerivation a ha x = PowerSeries.coeff 1 (a x) := rfl

theorem formalFirstCoefficientDerivation_fixes {F : Type*} [Field F] [Algebra F E]
    (a : E →+* E⟦X⟧) (ha : ∀ x, PowerSeries.constantCoeff (a x)=x)
    (hF : ∀ x : F,a (algebraMap F E x)=PowerSeries.C (algebraMap F E x)) (x : F) :
    formalFirstCoefficientDerivation a ha (algebraMap F E x) = 0 := by
  rw [formalFirstCoefficientDerivation_apply,hF]
  simp [PowerSeries.coeff_C]

#print axioms formalFirstCoefficientDerivation
#print axioms formalFirstCoefficientDerivation_fixes
end Vienna08
