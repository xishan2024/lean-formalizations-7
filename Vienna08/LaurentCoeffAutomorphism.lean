module
public import Vienna08.LaurentCalculus

@[expose] public section
open HahnSeries
open scoped LaurentSeries PowerSeries
namespace Vienna08
variable {E F : Type*} [Field E] [Field F]

/-- Coefficient map on the actual Laurent-series chart. -/
def laurentCoefficientMap (e : E →+* F) : E⸨X⸩ →+* F⸨X⸩ where
  toFun f := f.map e
  map_zero' := by ext n; simp
  map_one' := HahnSeries.map_one e.toMonoidWithZeroHom
  map_add' f g := HahnSeries.map_add e.toAddMonoidHom
  map_mul' f g := HahnSeries.map_mul e.toNonUnitalRingHom

@[simp] theorem laurentCoefficientMap_coeff (e : E →+* F) (f : E⸨X⸩) (n : ℤ) :
    (laurentCoefficientMap e f).coeff n = e (f.coeff n) := rfl

def laurentCoefficientEquiv (e : E ≃+* F) : E⸨X⸩ ≃+* F⸨X⸩ :=
  { laurentCoefficientMap e.toRingHom with
    invFun := laurentCoefficientMap e.symm.toRingHom
    left_inv := fun f => by ext n; simp
    right_inv := fun f => by ext n; simp }

@[simp] theorem laurentCoefficientEquiv_coeff (e : E ≃+* F) (f : E⸨X⸩) (n : ℤ) :
    (laurentCoefficientEquiv e f).coeff n = e (f.coeff n) := rfl

theorem laurentCoefficientMap_derivative [CharZero E] [CharZero F]
    (e : E →+* F) (f : E⸨X⸩) :
    laurentCoefficientMap e (LaurentSeries.derivative E f) =
      LaurentSeries.derivative F (laurentCoefficientMap e f) := by
  ext n
  simp only [laurentCoefficientMap_coeff,laurent_derivative_coeff,map_mul,map_intCast]

theorem laurentCoefficientMap_powerSeries (e : E →+* F) (f : E⟦X⟧) :
    laurentCoefficientMap e (f : E⸨X⸩) = ((PowerSeries.map e f : F⟦X⟧) : F⸨X⸩) := by
  ext n
  by_cases h : 0 ≤ n
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_map]
  · simp [PowerSeries.coeff_coe,lt_of_not_ge h]

#print axioms laurentCoefficientMap_derivative
end Vienna08
