module
public import Vienna08.LaurentCalculus

@[expose] public section
open HahnSeries Polynomial
open scoped LaurentSeries PowerSeries RatFunc
namespace Vienna08
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 230000
attribute [local instance 2000] Ring.toIntAlgebra

theorem laurentParam_derivative_div (A B : K⸨X⸩) (hB : B ≠ 0) :
    LaurentSeries.derivative K (A/B) =
      (LaurentSeries.derivative K A * B - A * LaurentSeries.derivative K B)/B^2 := by
  have h := laurentDerivative_mul (A/B) B
  rw [div_mul_cancel₀ A hB] at h
  apply (eq_div_iff (pow_ne_zero _ hB)).mpr
  field_simp [hB] at h ⊢
  linear_combination -h

theorem laurentDerivative_ratFunc_polynomial (p : K[X]) :
    LaurentSeries.derivative K ((p : RatFunc K) : K⸨X⸩) =
      (algebraMap (RatFunc K) K⸨X⸩ (algebraMap K[X] (RatFunc K) (Polynomial.derivative p))) := by
  calc
    _ = LaurentSeries.derivative K ((p : K⟦X⟧) : K⸨X⸩) :=
      congrArg (LaurentSeries.derivative K) (RatFunc.coe_coe p).symm
    _ = _ := by
      rw [laurentDerivative_coe_powerSeries, PowerSeries.derivative_coe]
      exact RatFunc.coe_coe (Polynomial.derivative p)

theorem rationalLaurentDerivative_closed (f : RatFunc K) :
    ∃ g : RatFunc K, (g : K⸨X⸩) = LaurentSeries.derivative K (f : K⸨X⸩) := by
  induction f using RatFunc.induction_on' with
  | _ p q hq =>
    let j := algebraMap K[X] (RatFunc K)
    let e := algebraMap (RatFunc K) K⸨X⸩
    refine ⟨(j (Polynomial.derivative p)*j q-j p*j (Polynomial.derivative q))/(j q)^2,?_⟩
    have heₚ : LaurentSeries.derivative K (e (j p)) = e (j (Polynomial.derivative p)) :=
      laurentDerivative_ratFunc_polynomial p
    have heq : LaurentSeries.derivative K (e (j q)) = e (j (Polynomial.derivative q)) :=
      laurentDerivative_ratFunc_polynomial q
    have hq' : e (j q) ≠ 0 := by
      simpa only [map_zero] using e.injective.ne ((IsFractionRing.injective K[X] (RatFunc K)).ne hq)
    change e ((j (Polynomial.derivative p)*j q-j p*j (Polynomial.derivative q))/(j q)^2) =
      LaurentSeries.derivative K (e (RatFunc.mk p q))
    rw [RatFunc.mk_eq_div]
    change e ((j (Polynomial.derivative p)*j q-j p*j (Polynomial.derivative q))/(j q)^2) =
      LaurentSeries.derivative K (e (j p / j q))
    rw [map_div₀ e (j p) (j q), laurentParam_derivative_div _ _ hq',heₚ,heq]
    simp only [map_div₀,map_mul,map_sub,map_pow]

noncomputable def rationalDerivativeFun (f : RatFunc K) : RatFunc K :=
  (rationalLaurentDerivative_closed f).choose

theorem rationalDerivativeFun_spec (f : RatFunc K) :
    algebraMap (RatFunc K) K⸨X⸩ (rationalDerivativeFun f) =
      LaurentSeries.derivative K (algebraMap (RatFunc K) K⸨X⸩ f) :=
  (rationalLaurentDerivative_closed f).choose_spec

set_option backward.isDefEq.respectTransparency false in
noncomputable def rationalParamDerivation (K : Type*) [Field K] [CharZero K] :
    Derivation ℤ (RatFunc K) (RatFunc K) := by
  let e := algebraMap (RatFunc K) K⸨X⸩
  let f : RatFunc K →+ RatFunc K :=
    { toFun := rationalDerivativeFun
      map_zero' := by
        apply e.injective
        change algebraMap (RatFunc K) K⸨X⸩ (rationalDerivativeFun 0) =
          algebraMap (RatFunc K) K⸨X⸩ 0
        rw [rationalDerivativeFun_spec]
        simp
      map_add' p q := by
        apply e.injective
        change e (rationalDerivativeFun (p+q)) = e (rationalDerivativeFun p+rationalDerivativeFun q)
        simp only [e,map_add,rationalDerivativeFun_spec] }
  refine @Derivation.mk' ℤ _ (RatFunc K) _ _ (RatFunc K) _ _ _
    (@LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) (RatFunc K) (RatFunc K) _ _
      Algebra.toModule inferInstance (AddHom.mk f f.map_add) ?_) ?_
  · intro r x
    change f ((Algebra.toModule : Module ℤ (RatFunc K)).smul r x) = r • f x
    have hs : (Algebra.toModule : Module ℤ (RatFunc K)).smul r x =
        (algebraMap ℤ (RatFunc K)) r * x :=
      @Algebra.smul_def ℤ (RatFunc K) _ _ _ r x
    rw [hs]
    have ht : (algebraMap ℤ (RatFunc K)) r = (r : RatFunc K) := by
      simpa only [Int.cast_id] using map_intCast (algebraMap ℤ (RatFunc K)) r
    rw [ht,← zsmul_eq_mul]
    exact f.map_zsmul r x
  · intro p q
    apply e.injective
    change e (rationalDerivativeFun (p*q)) =
      e (p*rationalDerivativeFun q+q*rationalDerivativeFun p)
    simp only [e,map_mul,map_add,rationalDerivativeFun_spec]
    exact laurentDerivative_mul _ _

theorem rationalParamDerivation_chart (f : RatFunc K) :
    algebraMap (RatFunc K) K⸨X⸩ (rationalParamDerivation K f) =
      LaurentSeries.derivative K (algebraMap (RatFunc K) K⸨X⸩ f) :=
  rationalDerivativeFun_spec f

theorem rationalParamDerivation_X :
    rationalParamDerivation K (RatFunc.X : RatFunc K) = 1 := by
  apply (algebraMap (RatFunc K) K⸨X⸩).injective
  rw [rationalParamDerivation_chart,map_one]
  change LaurentSeries.derivative K ((RatFunc.X : RatFunc K) : K⸨X⸩) = 1
  rw [RatFunc.coe_X, ← PowerSeries.coe_X, laurentDerivative_coe_powerSeries,
    PowerSeries.derivative_X, PowerSeries.coe_one]

/-- A rational exact differential has zero residue at the canonical parameter
zero. In particular it cannot equal a nonzero constant times dx/x. -/
theorem rational_no_primitive_X_inv (f : RatFunc K) {c : K} (hc : c ≠ 0) :
    rationalParamDerivation K f ≠ RatFunc.C c / RatFunc.X := by
  intro he
  have hh := congrArg (algebraMap (RatFunc K) K⸨X⸩) he
  rw [rationalParamDerivation_chart,map_div₀] at hh
  have hX : algebraMap (RatFunc K) K⸨X⸩ (RatFunc.X : RatFunc K) = single 1 1 := RatFunc.coe_X
  have hC : algebraMap (RatFunc K) K⸨X⸩ (RatFunc.C c) = (HahnSeries.C c : K⸨X⸩) := by
    calc
      _ = (((Polynomial.C c : K[X]) : K⟦X⟧) : K⸨X⸩) := (RatFunc.coe_coe (Polynomial.C c)).symm
      _ = _ := by rw [Polynomial.coe_C,PowerSeries.coe_C]
  rw [hX,hC,div_eq_mul_inv,inv_single,inv_one,C_mul_eq_smul] at hh
  have hr := congrArg localResidue hh
  rw [residue_exact] at hr
  have hEq : localResidue (c • (single (-1 : ℤ) (1 : K))) = c := by
    simp [localResidue,HahnSeries.coeff_smul]
  exact hc (hEq.symm.trans hr.symm)

end Vienna08
