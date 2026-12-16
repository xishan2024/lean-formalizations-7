module
public import Vienna08.TorusFormalWord
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section
open scoped PowerSeries
namespace Vienna08
variable {E : Type*} [Field E]

/-- The actual first coefficient of a centered formal torus path has the
expected integer weight, including negative powers. -/
theorem formal_centered_unit_zpow_coeff (u : (E⟦X⟧)ˣ)
    (h0 : PowerSeries.constantCoeff (u : E⟦X⟧) = 1)
    (n : ℤ) :
    PowerSeries.coeff 1 (↑(u^n) : E⟦X⟧) = (n:E) * PowerSeries.coeff 1 (u : E⟦X⟧) := by
  let c : ℤ → E := fun n => PowerSeries.coeff 1 (↑(u^n) : E⟦X⟧)
  have hu : Units.map (PowerSeries.constantCoeff (R:=E)).toMonoidHom u = 1 := Units.ext h0
  have hcenter (n : ℤ) : PowerSeries.constantCoeff (↑(u^n) : E⟦X⟧) = 1 := by
    change ((Units.map (PowerSeries.constantCoeff (R:=E)).toMonoidHom (u^n) : Eˣ) : E) = 1
    rw [map_zpow,hu,one_zpow]
    rfl
  have hAdd (a b : ℤ) : c (a+b)=c a+c b := by
    simp only [c,zpow_add,Units.val_mul,PowerSeries.coeff_one_mul,hcenter,mul_one]
  have hz : c 0=0 := by simp [c]
  have ho : c 1 = PowerSeries.coeff 1 (u : E⟦X⟧) := by simp [c]
  have hNat (m : ℕ) : c (m:ℤ) = (m:E) * c 1 := by
    induction m with
    | zero => simp [hz]
    | succ m hm => rw [Nat.cast_succ,Nat.cast_succ,hAdd,hm,add_mul,one_mul]
  have hNeg (m : ℤ) : c (-m) = -c m := by
    have hh := hAdd m (-m)
    rw [add_neg_cancel,hz] at hh
    exact eq_neg_of_add_eq_zero_right hh.symm
  rcases n with m|m
  · simpa only [Int.ofNat_eq_natCast,Int.cast_natCast,ho] using hNat m
  · have hm : (Int.negSucc m : ℤ) = -((m+1:ℕ):ℤ) := by omega
    rw [hm,Int.cast_neg,Int.cast_natCast,neg_mul]
    rw [← ho]
    show c (-((m+1:ℕ):ℤ)) = -_
    rw [hNeg,hNat]

#print axioms formal_centered_unit_zpow_coeff
end Vienna08
