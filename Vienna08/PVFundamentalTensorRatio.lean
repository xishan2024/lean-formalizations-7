module
public import Vienna08.DifferentialTensorProduct
public import Vienna08.DifferentialFundamentalMatrixRatio
public import Vienna08.DifferentialRelationConstantDescent

@[expose] public section
open Matrix
open scoped TensorProduct Differential
namespace Vienna08
attribute [local instance 2000] Ring.toIntAlgebra

variable {F E I : Type*} [Field F] [Field E] [Algebra F E] [Differential F] [Differential E]
  [DifferentialAlgebra F E] [Fintype I] [DecidableEq I]

/-- The Picard–Vessiot ratio in the actual tensor algebra has constant
entries. Also pin down the derivation on both coefficient inclusions. -/
theorem PV_fundamental_tensor_ratio_constant
    (A : Matrix I I F) (Y Yinv : Matrix I I E) (hI : Y*Yinv=1) (hIr : Yinv*Y=1)
    (hY : differentialMatrix Differential.deriv Y = A.map (algebraMap F E) * Y) :
    let T := E ⊗[F] E
    let l : E →ₐ[F] T := Algebra.TensorProduct.includeLeft
    let r : E →ₐ[F] T := Algebra.TensorProduct.includeRight
    ∃ D : Derivation ℤ T T,
      (∀ x : E, D (l x) = l x′ ∧ D (r x) = r x′) ∧
      differentialMatrix D (Yinv.map l * Y.map r) = 0 := by
  let T := E ⊗[F] E
  let l : E →ₐ[F] T := Algebra.TensorProduct.includeLeft
  let r : E →ₐ[F] T := Algebra.TensorProduct.includeRight
  obtain ⟨D,hD⟩ := exists_tensorProduct_differential (F:=F) (E:=E)
  have hL (x : E) : D (l x) = l x′ := by
    change D (x ⊗ₜ[F] (1:E)) = x′ ⊗ₜ[F] (1:E)
    rw [hD,Derivation.map_one_eq_zero,TensorProduct.tmul_zero,add_zero]
  have hR (x : E) : D (r x) = r x′ := by
    change D ((1:E) ⊗ₜ[F] x) = (1:E) ⊗ₜ[F] x′
    rw [hD,Derivation.map_one_eq_zero,TensorProduct.zero_tmul,zero_add]
  have hM (f : E →ₐ[F] T) (hf : ∀ x, D (f x) = f x′) :
      differentialMatrix D (Y.map f) = A.map (algebraMap F T) * Y.map f := by
    have ha : (A.map (algebraMap F E)).map f = A.map (algebraMap F T) := by
      ext i j
      exact f.commutes (A i j)
    have h₁ : differentialMatrix D (Y.map f) = (differentialMatrix Differential.deriv Y).map f := by
      ext i j
      exact hf (Y i j)
    rw [h₁,hY]
    rw [show ((A.map (algebraMap F E)) * Y).map f =
      (A.map (algebraMap F E)).map f * Y.map f from (Matrix.map_mul (f:=f.toRingHom)),ha]
  have hL₀ : Y.map l * Yinv.map l = 1 := by
    have h := congrArg (Matrix.map · l) hI
    change (_ : Matrix I I E).map l.toRingHom = (1 : Matrix I I E).map l.toRingHom at h
    rw [Matrix.map_mul,Matrix.map_one] at h <;> try simp
    exact h
  have hL₁ : Yinv.map l * Y.map l = 1 := by
    have h := congrArg (Matrix.map · l) hIr
    change (_ : Matrix I I E).map l.toRingHom = (1 : Matrix I I E).map l.toRingHom at h
    rw [Matrix.map_mul,Matrix.map_one] at h <;> try simp
    exact h
  have hU : IsUnit (Y.map l) := ⟨⟨_,Yinv.map l,hL₀,hL₁⟩,rfl⟩
  refine ⟨D,fun x => ⟨hL x,hR x⟩,?_⟩
  apply differential_fundamentalMatrix_ratio_constant D (hM l hL) (hM r hR) hU
  rw [← Matrix.mul_assoc,hL₀,Matrix.one_mul]

#print axioms PV_fundamental_tensor_ratio_constant
end Vienna08
