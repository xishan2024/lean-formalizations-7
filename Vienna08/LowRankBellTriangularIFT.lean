module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

@[expose] public section
open Function
namespace Vienna08

variable {X Y V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A positive quadratic diagonal block into the continuous dual is
invertible in finite dimension. -/
theorem lowRank_positive_dualCLM_invertible [FiniteDimensional ℝ X]
    (L : X →L[ℝ] X →L[ℝ] ℝ) (hL : ∀ x, x ≠ 0 → 0 < L x x) : L.IsInvertible := by
  classical
  let e : X ≃ₗ[ℝ] (X →L[ℝ] ℝ) :=
    (Module.Basis.ofVectorSpace ℝ X).toDualEquiv.trans LinearMap.toContinuousLinearMap
  let A : X →ₗ[ℝ] X := e.symm.toLinearMap.comp L.toLinearMap
  have hLinj : Function.Injective L := by
    intro x y h
    by_contra hne
    have hn : L (x-y) = 0 := by rw [map_sub,h,sub_self]
    have hh := hL (x-y) (sub_ne_zero.mpr hne)
    simp [hn] at hh
  have hAinj : Function.Injective A := e.symm.injective.comp hLinj
  have hAsur := LinearMap.surjective_of_injective hAinj
  have hLsur : Function.Surjective L := by
    intro d
    obtain ⟨x,hx⟩ := hAsur (e.symm d)
    apply Exists.intro x
    exact e.symm.injective hx
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hLinj,hLsur⟩).toContinuousLinearEquiv,rfl⟩

/-- The invertibility condition in the implicit function theorem follows
from invertibility of the diagonal blocks of a triangular derivative. -/
theorem lowRank_triangularCLM_invertible {A : X →L[ℝ] Y} {C : V →L[ℝ] W}
    (hA : A.IsInvertible) (B : X →L[ℝ] W) (hC : C.IsInvertible) :
    let D := (A.comp (ContinuousLinearMap.fst ℝ X V)).prod
      (B.comp (ContinuousLinearMap.fst ℝ X V) + C.comp (ContinuousLinearMap.snd ℝ X V))
    D.IsInvertible := by
  let D := (A.comp (ContinuousLinearMap.fst ℝ X V)).prod
      (B.comp (ContinuousLinearMap.fst ℝ X V) + C.comp (ContinuousLinearMap.snd ℝ X V))
  let E := (A.inverse.comp (ContinuousLinearMap.fst ℝ Y W)).prod
    (C.inverse.comp ((ContinuousLinearMap.snd ℝ Y W) -
      (B.comp (A.inverse.comp (ContinuousLinearMap.fst ℝ Y W)))))
  change D.IsInvertible
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := E)
  · ext p <;> simp [D,E,hA.self_apply_inverse,hC.self_apply_inverse]
  · ext p <;> simp [D,E,hA.inverse_apply_self,hC.inverse_apply_self]

#print axioms lowRank_positive_dualCLM_invertible
#print axioms lowRank_triangularCLM_invertible
end Vienna08
