module
public import Vienna08.FixedCurvePoleAffine
public import Vienna08.RelativeExactLogTraceDescent

@[expose] public section
open Polynomial HahnSeries
open scoped LaurentSeries
namespace Vienna08

variable {K E C H : Type*} [Field K] [CharZero K] [Field E] [CharZero E] [Field C] [Field H]
  [Algebra K E] [Algebra K C] [Algebra K H] [Algebra E H] [IsScalarTower K E H]

/-- Every two coordinates of a one-variable function field satisfy
a nonzero bivariate relation over the fixed field. -/
theorem fixedCurve_pair_bivariate_relation (t : C)
    (h : ∀ x : C, IsAlgebraic (Algebra.adjoin K ({t} : Set C)) x) (y z : C) :
    ∃ p : (Polynomial K)[X], p≠0 ∧ p.eval₂ (Polynomial.aeval y).toRingHom z=0 := by
  by_cases hy : IsAlgebraic K y
  · obtain ⟨q,hq,hqy⟩ := hy
    refine ⟨Polynomial.C q,by simpa using hq,?_⟩
    rw [eval₂_C]
    exact hqy
  · exact nonzero_bivariate_of_algebraic_adjoin (isAlgebraic_transfer_singleton hy (h y) (h z))

/-- If normalized trace and norm came from one fixed curve, their
algebraic relation would force the powered ratio of the two given
Laurent ordinate values to be algebraic. -/
theorem fixedCurve_normalized_twoPole_contradiction
    (e₁ e₂ : H →ₐ[E] E⸨X⸩) (y z y₀ z₀ : H)
    (hy₁ : 0≤(e₁ y).order) (hy₂ : 0≤(e₂ y).order)
    (hz₁ : (e₁ z).order<0) (hz₂ : (e₂ z).order<0)
    (ht : Transcendental K ((e₁ y).coeff 0 / (e₂ y).coeff 0))
    (m : ℕ) (hm : 0<m) (a b c : E) (ha : a≠0) (hc : c≠0)
    (hZ : z₀=algebraMap E H a*z+algebraMap E H b)
    (hY : y₀=algebraMap E H c*y^m)
    (p : (Polynomial K)[X]) (hp : p≠0) (he : p.eval₂ (Polynomial.aeval y₀).toRingHom z₀=0) :
    False := by
  have localResidue (e : H →ₐ[E] E⸨X⸩) (hy : 0≤(e y).order) (hz : (e z).order<0) :
      IsAlgebraic K (c*((e y).coeff 0)^m) := by
    have hordZ : (e z₀).order<0 := by
      rw [hZ,map_add,map_mul,AlgHom.commutes,AlgHom.commutes]
      exact laurent_affine_pole (e z) hz a b ha
    have hY₁ : e y₀=algebraMap E E⸨X⸩ c*(e y)^m := by rw [hY,map_mul,map_pow,AlgHom.commutes]
    have hYY := laurent_power_residue (e y) hy c m
    have hYorder : 0≤(e y₀).order := hY₁.symm ▸ hYY.1
    have he' := congrArg e.toRingHom he
    rw [Polynomial.hom_eval₂,map_zero] at he'
    have hcomp : e.toRingHom.comp (Polynomial.aeval y₀).toRingHom =
        Polynomial.eval₂RingHom ((algebraMap E E⸨X⸩).comp (algebraMap K E)) (e y₀) := by
      apply Polynomial.ringHom_ext
      · intro k
        simp [IsScalarTower.algebraMap_apply K E H]
      · simp
    rw [hcomp] at he'
    have hres := pole_relation_residue_algebraic (e y₀) (e z₀) hYorder hordZ p hp he'
    rwa [hY₁,hYY.2] at hres
  have hA := (localResidue e₁ hy₁ hz₁).mul (localResidue e₂ hy₂ hz₂).inv
  rw [← div_eq_mul_inv,mul_div_mul_left _ _ hc,← div_pow] at hA
  exact (Transcendental.pow ht hm) hA

#print axioms fixedCurve_normalized_twoPole_contradiction
end Vienna08
