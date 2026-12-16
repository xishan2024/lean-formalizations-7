module

public import Vienna08.MatrixPositivity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

open Matrix Unitary
open scoped BigOperators ComplexOrder Kronecker InnerProductSpace
namespace Vienna08

abbrev QubitOperator := Matrix Qubit Qubit ℂ

noncomputable def spectralVector {A : QubitOperator} (hA : A.IsHermitian)
    (j : Qubit) : Qubit → ℂ := hA.eigenvectorBasis j

theorem spectralVector_unit {A : QubitOperator} (hA : A.IsHermitian) (j : Qubit) :
    unitVector (spectralVector hA j) := by
  unfold unitVector spectralVector
  change dotProduct (star (⇑(hA.eigenvectorBasis j))) (⇑(hA.eigenvectorBasis j)) = 1
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hA.eigenvectorBasis.orthonormal.1 j]
  norm_num

theorem spectral_entries {A : QubitOperator} (hA : A.IsHermitian) (i j : Qubit) :
    A i j = ∑ k : Qubit,
      (hA.eigenvalues k : ℂ) * (spectralVector hA k i * star (spectralVector hA k j)) := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  change
    ((hA.eigenvectorUnitary : QubitOperator) *
      diagonal (fun k : Qubit => (hA.eigenvalues k : ℂ)) *
      (hA.eigenvectorUnitary : QubitOperator)ᴴ) i j = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.mul_diagonal, Function.comp_apply, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, spectralVector]
  change (spectralVector hA k i * (hA.eigenvalues k : ℂ)) * star (spectralVector hA k j) = _
  unfold spectralVector
  ring

/-- Import adapter: a trace-one finite nonnegative combination of tensor
products of positive qubit operators is separable in the pure-projector
sense used by this project. No invertibility is required. -/
theorem positiveProductExpansion_isSeparable
    {A : Operator} (htr : (∑ i, A i i) = 1) (n : ℕ)
    (w : Fin n → ℝ) (P Q : Fin n → QubitOperator)
    (hw : ∀ t, 0 ≤ w t) (hP : ∀ t, (P t).PosSemidef) (hQ : ∀ t, (Q t).PosSemidef)
    (hA : ∀ i j, A i j =
      ∑ t, (w t : ℂ) * (P t i.1 j.1 * Q t i.2 j.2)) :
    isSeparable A := by
  classical
  let I := Fin n × Qubit × Qubit
  let a : I → Qubit → ℂ := fun z => spectralVector (hP z.1).isHermitian z.2.1
  let b : I → Qubit → ℂ := fun z => spectralVector (hQ z.1).isHermitian z.2.2
  let v : I → ℝ := fun z =>
    w z.1 * (hP z.1).isHermitian.eigenvalues z.2.1 *
      (hQ z.1).isHermitian.eigenvalues z.2.2
  have hunit (z : I) : unitVector (a z) ∧ unitVector (b z) :=
    ⟨spectralVector_unit _ _, spectralVector_unit _ _⟩
  have hterm (i j : Basis) :
      A i j = ∑ z : I, (v z : ℂ) * productProjector (a z) (b z) i j := by
    rw [hA, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_prod_type, spectral_entries (hP t).isHermitian,
      spectral_entries (hQ t).isHermitian, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp only [v, a, b, productProjector, Complex.ofReal_mul, star_mul]
    ring
  have hv (z : I) : 0 ≤ v z :=
    mul_nonneg (mul_nonneg (hw z.1) ((hP z.1).eigenvalues_nonneg z.2.1))
      ((hQ z.1).eigenvalues_nonneg z.2.2)
  have hs : (∑ z : I, v z) = 1 := by
    have hc : (∑ z : I, (v z : ℂ)) = 1 := by
      calc
        (∑ z : I, (v z : ℂ)) =
            ∑ z : I, (v z : ℂ) * ∑ i, productProjector (a z) (b z) i i := by
          apply Finset.sum_congr rfl
          intro z _
          rw [productProjector_trace _ _ (hunit z).1 (hunit z).2, mul_one]
        _ = ∑ i, A i i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (hterm i i).symm
        _ = 1 := htr
    exact_mod_cast hc
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, (fun k => v (e.symm k)), (fun k => a (e.symm k)),
    (fun k => b (e.symm k)), (fun k => hv _), ?_, (fun k => hunit _), ?_⟩
  · rw [← hs]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  · intro i j
    rw [hterm]
    exact Fintype.sum_equiv e _ _ (fun z => by simp)

end Vienna08
