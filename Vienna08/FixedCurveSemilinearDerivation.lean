module
public import Vienna08.FixedCurveRelativeDerivation
public import Vienna08.FixedCurveConcreteBaseChange

@[expose] public section
open scoped Differential TensorProduct
namespace Vienna08

/-- Conjugation by a field automorphism transports an actual derivation. -/
def conjugateFieldDerivation {L : Type*} [Field L] (σ : L ≃+* L) (d : Derivation ℤ L L) :
    Derivation ℤ L L where
  toFun x := σ (d (σ.symm x))
  map_add' x y := by simp
  map_smul' r x := by
    change σ (d (σ.symm (r • x))) = r • σ (d (σ.symm x))
    rw [map_zsmul,map_zsmul,map_zsmul]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change σ (d (σ.symm (x*y))) = x*σ (d (σ.symm y))+y*σ (d (σ.symm x))
    rw [map_mul,d.leibniz,map_add,smul_eq_mul,smul_eq_mul,map_mul,map_mul,
      σ.apply_symm_apply,σ.apply_symm_apply]

theorem semilinear_relativeDerivation_commutes
    {F B : Type*} [Field F] [CharZero F] [Field B] [Algebra F B]
    (d : Derivation ℤ B B) (σ : B ≃+* B) (τ : F ≃+* F)
    (hF : ∀ a : F,d (algebraMap F B a)=0)
    (hσ : ∀ a : F, σ (algebraMap F B a)=algebraMap F B (τ a))
    (t : B) (ht : σ t=t) (hdt : σ (d t)=d t)
    (hA : ∀ x : B, IsAlgebraic (Algebra.adjoin F ({t} : Set B)) x) :
    ∀ x : B, σ (d x)=d (σ x) := by
  let δ := conjugateFieldDerivation σ d
  have he : δ=d := by
    apply derivation_along_trdegOne_ext (K:=F) δ d t hA
    · intro a
      have hs : σ.symm (algebraMap F B a)=algebraMap F B (τ.symm a) := by
        apply σ.injective
        rw [σ.apply_symm_apply,hσ,τ.apply_symm_apply]
      change σ (d (σ.symm (algebraMap F B a)))=d (algebraMap F B a)
      rw [hs,hF,hF,map_zero]
    · have hs : σ.symm t=t := σ.symm_apply_eq.mpr ht.symm
      change σ (d (σ.symm t))=d t
      rwa [hs]
  intro x
  have hh := DFunLike.congr_fun he (σ x)
  change σ (d (σ.symm (σ x))) = d (σ x) at hh
  rwa [σ.symm_apply_apply] at hh

#print axioms semilinear_relativeDerivation_commutes
end Vienna08
