module
public import Vienna08.JordanEigenbasis
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
open Matrix Module
namespace Vienna08
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Jordan–Chevalley in matrix coordinates, with the semisimple part
diagonal and the same dimension as the original ambient matrix. -/
theorem matrix_exists_jordan_orbitForm (M : Matrix I I ℂ) :
    ∃ (P Q : Matrix I I ℂ) (a : I → ℂ) (N : Matrix I I ℂ),
      P*Q=1 ∧ Q*P=1 ∧ IsNilpotent N ∧ Commute (diagonal a) N ∧
      M=P*(diagonal a+N)*Q := by
  classical
  let A := Matrix.toLinAlgEquiv' M
  let b₀ := Pi.basisFun ℂ I
  obtain ⟨N,S,hN,hA,hC,t,b,eigenval,hv⟩ := exists_commuting_Jordan_eigenbasis A
  letI : Finite t := Module.Finite.finite_basis b
  letI : Fintype t := Fintype.ofFinite t
  let e : t ≃ I := Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_basis b,
    ← Module.finrank_eq_card_basis b₀])
  let b' := b.reindex e
  let a (i : I) : ℂ := eigenval (e.symm i)
  let P := b₀.toMatrix b'
  let Q := b'.toMatrix b₀
  let j := LinearMap.toMatrixAlgEquiv b'
  have hEig (i : I) : S (b' i) = a i • b' i := by simpa [b',a] using hv (e.symm i)
  have hd : j S = diagonal a := by
    ext i k
    rw [LinearMap.toMatrixAlgEquiv_apply,hEig,map_smul, Finsupp.smul_apply,Module.Basis.repr_self]
    by_cases h : i=k
    · subst i; simp
    · simp [diagonal_apply,h,Ne.symm h]
  have hjA : j A = diagonal a+j N := by rw [hA,map_add,hd]
  refine ⟨P,Q,a,j N,Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    Module.Basis.toMatrix_mul_toMatrix_flip _ _,hN.map j.toRingHom,?_,?_⟩
  · rw [← hd]; exact hC.map j.toRingHom
  · rw [← hjA]
    have hh := (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b₀ b' b₀ b' A).symm
    have hA0 : LinearMap.toMatrix b₀ b₀ A = M := by
      change LinearMap.toMatrix (Pi.basisFun ℂ I) (Pi.basisFun ℂ I) A = M
      rw [LinearMap.toMatrix_eq_toMatrix']
      exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' M
    rw [hA0] at hh
    exact hh

#print axioms matrix_exists_jordan_orbitForm
end Vienna08
