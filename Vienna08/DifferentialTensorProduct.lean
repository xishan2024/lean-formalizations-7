module
public import Vienna08.RelativeDerivationDualTensor
public import Mathlib.RingTheory.Derivation.DifferentialRing

@[expose] public section
open scoped DualNumber TensorProduct Differential
namespace Vienna08
attribute [local instance 2000] Ring.toIntAlgebra

variable {E B : Type*} [CommRing E] [CommRing B]

/-- Tangent ring map along any coefficient embedding. -/
def dualMapAlong (f : E →+* B) (D : Derivation ℤ E E) : E →+* B[ε] where
  toFun a := ⟨f a,f (D a)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by
    ext <;> change _ = _
    · exact map_add f a b
    · change f (D (a+b)) = f (D a) + f (D b)
      rw [map_add,map_add]
  map_mul' a b := by
    ext
    · exact map_mul f a b
    · change f (D (a*b)) = f a*f (D b)+f (D a)*f b
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,mul_comm (f b)]

@[simp] theorem dualMapAlong_fst (f : E →+* B) (D : Derivation ℤ E E) (a : E) :
    (dualMapAlong f D a).fst = f a := rfl

@[simp] theorem dualMapAlong_snd (f : E →+* B) (D : Derivation ℤ E E) (a : E) :
    (dualMapAlong f D a).snd = f (D a) := rfl

def tensorAlgLiftSameBase {F E B : Type*} [CommRing F] [CommRing E] [CommRing B]
    [Algebra F E] [Algebra F B] (f g : E →ₐ[F] B) : E ⊗[F] E →ₐ[F] B := by
  letI : IsScalarTower F F B := ⟨fun a b x => by
    change (a*b) • x = a • b • x
    exact mul_smul a b x⟩
  exact Algebra.TensorProduct.lift (R:=F) (S:=F) f g (fun _ _ => Commute.all _ _)

theorem tensorAlgLiftSameBase_tmul {F E B : Type*} [CommRing F] [CommRing E] [CommRing B]
    [Algebra F E] [Algebra F B] (f g : E →ₐ[F] B) (a b : E) :
    tensorAlgLiftSameBase f g (a ⊗ₜ[F] b) = f a * g b := by
  unfold tensorAlgLiftSameBase
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

section Tensor
variable {F : Type*} [CommRing F] [Algebra F E]
  [Differential F] [Differential E] [DifferentialAlgebra F E]

/-- Nonconstant-base differentiation of a tensor product, by a common
twisted base map into the dual-number ring. The two coefficient derivatives
are balanced without demanding either one be F-linear. -/
theorem exists_tensorProduct_differential :
    ∃ D : Derivation ℤ (E ⊗[F] E) (E ⊗[F] E),
      ∀ a b : E, D (a ⊗ₜ[F] b) = (a′ ⊗ₜ[F] b) + (a ⊗ₜ[F] b′) := by
  let T := E ⊗[F] E
  let l : E →ₐ[F] T := Algebra.TensorProduct.includeLeft
  let r : E →ₐ[F] T := Algebra.TensorProduct.includeRight
  let v := dualMapAlong (algebraMap F T) Differential.deriv
  letI : Algebra F T[ε] := v.toAlgebra
  let U (g : E →ₐ[F] T) : E →ₐ[F] T[ε] :=
    { dualMapAlong g.toRingHom Differential.deriv with
      commutes' := by
        intro a
        ext
        · exact g.commutes a
        · change g ((algebraMap F E a)′) = algebraMap F T a′
          rw [deriv_algebraMap]
          exact g.commutes _ }
  let Δ : T →ₐ[F] T[ε] := tensorAlgLiftSameBase (U l) (U r)
  have hΔ (a b : E) : Δ (a ⊗ₜ[F] b) = U l a * U r b :=
    tensorAlgLiftSameBase_tmul _ _ _ _
  have hfirst (x : T) : (Δ x).fst = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [hΔ]
      change (a ⊗ₜ[F] (1:E))*((1:E) ⊗ₜ[F] b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    | add x y hx hy => simpa only [map_add,TrivSqZeroExt.fst_add,hx,hy]
  let s : T →+ T :=
    { toFun := fun x => (Δ x).snd
      map_zero' := by simp
      map_add' := by intro x y; simp }
  let D : Derivation ℤ T T := Derivation.mk' s.toIntLinearMap (fun a b => by
    change (Δ (a*b)).snd = a*(Δ b).snd+b*(Δ a).snd
    rw [map_mul,DualNumber.snd_mul,hfirst,hfirst,mul_comm b])
  refine ⟨D,fun a b => ?_⟩
  change (Δ (a ⊗ₜ[F] b)).snd = _
  rw [hΔ,DualNumber.snd_mul]
  change (a ⊗ₜ[F] (1:E))*((1:E) ⊗ₜ[F] b′) +
    (a′ ⊗ₜ[F] (1:E))*((1:E) ⊗ₜ[F] b) = _
  simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  exact add_comm _ _

#print axioms exists_tensorProduct_differential
end Tensor
end Vienna08
