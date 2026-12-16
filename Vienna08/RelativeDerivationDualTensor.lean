module
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section
open scoped DualNumber TensorProduct
namespace Vienna08

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The tangent map into dual numbers is an actual algebra homomorphism
whenever the underlying derivation fixes the base. -/
def relativeDerivationDualPoint (D : Derivation ℤ E E)
    (h : ∀ a : F,D (algebraMap F E a)=0) : E →ₐ[F] E[ε] where
  toFun a := ⟨a,D a⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by
    ext
    · rfl
    · exact map_add D a b
  map_mul' a b := by
    ext
    · rfl
    · change D (a*b) = a * D b + D a * b
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
  commutes' a := by
    ext
    · rfl
    · exact h a

@[simp] theorem relativeDerivationDualPoint_fst (D : Derivation ℤ E E)
    (h : ∀ a : F,D (algebraMap F E a)=0) (a : E) :
    (relativeDerivationDualPoint D h a).fst = a := rfl

@[simp] theorem relativeDerivationDualPoint_snd (D : Derivation ℤ E E)
    (h : ∀ a : F,D (algebraMap F E a)=0) (a : E) :
    (relativeDerivationDualPoint D h a).snd = D a := rfl

/-- The relative derivation supplies an E-point over the dual numbers from
the two inclusions of the actual tensor-product coordinate algebra. -/
def relativeDerivationTensorPoint (D : Derivation ℤ E E)
    (h : ∀ a : F,D (algebraMap F E a)=0) : E ⊗[F] E →ₐ[E] E[ε] :=
  Algebra.TensorProduct.lift (Algebra.ofId E _) (relativeDerivationDualPoint D h)
    (fun x y => Commute.all _ _)

theorem relativeDerivationTensorPoint_tmul (D : Derivation ℤ E E)
    (h : ∀ a : F,D (algebraMap F E a)=0) (a b : E) :
    (relativeDerivationTensorPoint D h (a ⊗ₜ[F] b)).fst = a*b ∧
    (relativeDerivationTensorPoint D h (a ⊗ₜ[F] b)).snd = a*D b := by
  rw [relativeDerivationTensorPoint,Algebra.TensorProduct.lift_tmul]
  change a*b=a*b ∧ a*D b+0*b=a*D b
  simp

#print axioms relativeDerivationTensorPoint_tmul
end Vienna08
