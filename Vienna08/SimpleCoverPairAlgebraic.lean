module
public import Vienna08.SimpleActualPoleCoordinates
public import Vienna08.RepeatedCoverLiouvillianStep

@[expose] public section
namespace Vienna08

variable {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G] [Algebra F G]

/-- The two genuine logarithmic ordinates on the simple-spectrum
optimizer curve are algebraic over its moving parameter. -/
theorem simpleActual_pair_algebraic_over_chart {u : F} {t b r : G}
    (hb : (5/4)*b^2-(algebraMap F G u)*b+simpleHypConstant t=0)
    (hr : r^2=(simpleHypW t^2+b^2)/(1-simpleHypZ t)^2) :
    IsAlgebraic (Algebra.adjoin F ({t} : Set G)) (simpleCurveLogArg r) ∧
    IsAlgebraic (Algebra.adjoin F ({t} : Set G))
      (simpleCurveLog (algebraMap F G u) (simpleHypZ t) (simpleHypW t) b r) := by
  let T := IntermediateField.adjoin F ({t} : Set G)
  let q : T := ⟨t,IntermediateField.subset_adjoin F _ (Set.mem_singleton _)⟩
  let j := algebraMap T G
  have hC (x : F) : IsAlgebraic T (algebraMap F G x) := by
    rw [IsScalarTower.algebraMap_apply F T G]
    exact isAlgebraic_algebraMap _
  have hf (a b : ℕ) : IsAlgebraic T ((a:G)/b) := by
    rw [div_eq_mul_inv]
    exact (isAlgebraic_natCast a).mul (isAlgebraic_natCast b).inv
  have hw : IsAlgebraic T (simpleHypW t) := by
    have e : j (simpleHypW q)=simpleHypW t := by
      simp only [simpleHypW,map_add,map_sub,map_mul,map_pow,map_div₀,map_one,map_ofNat]
      rfl
    rw [← e]
    exact isAlgebraic_algebraMap _
  have hZ : IsAlgebraic T (simpleHypZ t) := by
    have e : j (simpleHypZ q)=simpleHypZ t := by
      simp only [simpleHypZ,map_add,map_sub,map_mul,map_pow,map_div₀,map_one,map_ofNat]
      rfl
    rw [← e]
    exact isAlgebraic_algebraMap _
  have ha : IsAlgebraic T (simpleHypConstant t) := by
    have e : j (simpleHypConstant q)=simpleHypConstant t := by
      simp only [simpleHypConstant,simpleHypW,simpleHypZ,map_add,map_sub,map_mul,map_pow,map_div₀,map_one,map_ofNat]
      rfl
    rw [← e]
    exact isAlgebraic_algebraMap _
  have hb₀ : ((5/2)*b-algebraMap F G u)^2=(algebraMap F G u)^2-5*simpleHypConstant t := by
    linear_combination 5*hb
  have hb' : IsAlgebraic T ((5/2)*b-algebraMap F G u) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [hb₀]
    exact ((hC u).pow 2).sub ((isAlgebraic_natCast 5).mul ha)
  have hbA : IsAlgebraic T b := by
    rw [show b=(2/5)*(((5/2)*b-algebraMap F G u)+algebraMap F G u) by ring]
    exact (hf 2 5).mul (hb'.add (hC u))
  have hrA : IsAlgebraic T r := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [hr,div_eq_mul_inv]
    exact ((hw.pow 2).add (hbA.pow 2)).mul ((isAlgebraic_one.sub hZ).pow 2).inv
  have h4 : IsAlgebraic T ((1:G)/4) := by simpa only [Nat.cast_one,Nat.cast_ofNat] using hf 1 4
  have h2 : IsAlgebraic T ((1:G)/2) := by simpa only [Nat.cast_one,Nat.cast_ofNat] using hf 1 2
  constructor
  · apply IntermediateField.isAlgebraic_adjoin_iff.mp
    unfold simpleCurveLogArg
    rw [div_eq_mul_inv]
    exact (isAlgebraic_one.add hrA).mul (isAlgebraic_one.sub hrA).inv
  · apply IntermediateField.isAlgebraic_adjoin_iff.mp
    unfold simpleCurveLog
    rw [div_eq_mul_inv]
    have hn : IsAlgebraic T (2*r*b*(1-simpleHypZ t)*((5/4)*simpleHypZ t-1/4)) := by
      exact ((((isAlgebraic_natCast 2).mul hrA).mul hbA).mul (isAlgebraic_one.sub hZ)).mul
        (((hf 5 4).mul hZ).sub h4)
    have hd : IsAlgebraic T (simpleHypW t*((1/2)*b-algebraMap F G u*simpleHypW t)) :=
      hw.mul ((h2.mul hbA).sub ((hC u).mul hw))
    exact hn.mul hd.inv

#print axioms simpleActual_pair_algebraic_over_chart
end Vienna08
