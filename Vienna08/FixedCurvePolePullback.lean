module
public import Vienna08.FixedCurveTwoPoleObstruction

@[expose] public section
open Polynomial HahnSeries
open scoped LaurentSeries
namespace Vienna08

variable {K F S E : Type*} [Field K] [Field F] [Field S] [Field E]
  [CharZero K] [CharZero F] [Algebra K F] [Algebra F S] [Algebra F E]
  [Algebra K S] [Algebra K E] [IsScalarTower K F S] [IsScalarTower K F E]

/-- The pole charts are needed only on the optimizer curve, not on a
common finite cover with the other curve. Pull the polynomial identity
back along the optimizer's injective inclusion. -/
theorem fixedCurve_normalized_twoPole_pullback
    (j : S →ₐ[F] E) (e₁ e₂ : S →ₐ[F] F⸨X⸩) (y z : S)
    (hy₁ : 0≤(e₁ y).order) (hy₂ : 0≤(e₂ y).order)
    (hz₁ : (e₁ z).order<0) (hz₂ : (e₂ z).order<0)
    (ht : Transcendental K ((e₁ y).coeff 0 / (e₂ y).coeff 0))
    (m : ℕ) (hm : 0<m) (b c : F) (hc : c≠0)
    (p : (Polynomial K)[X]) (hp : p≠0)
    (he : p.eval₂ (Polynomial.aeval (algebraMap F E c*(j y)^m)).toRingHom
      ((m:E)*j z+algebraMap F E b)=0) : False := by
  let Y := algebraMap F S c*y^m
  let Z := (m:S)*z+algebraMap F S b
  have hY : j Y=algebraMap F E c*(j y)^m := by simp [Y]
  have hZ : j Z=(m:E)*j z+algebraMap F E b := by simp [Z]
  have hcomp : j.toRingHom.comp (Polynomial.aeval (R:=K) Y).toRingHom =
      (Polynomial.aeval (R:=K) (j Y)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro k
      simp [IsScalarTower.algebraMap_apply K F S,IsScalarTower.algebraMap_apply K F E]
    · simp
  have hl : p.eval₂ (Polynomial.aeval (R:=K) Y).toRingHom Z=0 := by
    apply j.injective
    change j.toRingHom (p.eval₂ (Polynomial.aeval (R:=K) Y).toRingHom Z)=j.toRingHom 0
    rw [Polynomial.hom_eval₂,map_zero,hcomp,hY,show j.toRingHom Z = _ from hZ]
    exact he
  exact fixedCurve_normalized_twoPole_contradiction e₁ e₂ y z Y Z hy₁ hy₂ hz₁ hz₂ ht
    m hm (m:F) b c (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)) hc (by simp [Z]) rfl p hp hl

#print axioms fixedCurve_normalized_twoPole_pullback
end Vienna08
