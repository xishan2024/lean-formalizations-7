module
public import Vienna08.TiltedSingularReconstruction

@[expose] public section
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace Vienna08

/-- Umegaki relative entropy: subtract the self cross-entropy from the
support-aware cross-entropy. The input-dependent term is fixed in the
separable minimization. -/
noncomputable def manuscriptRelativeEntropy (ρ A : Operator) : EReal :=
  operatorCrossEntropy ρ A - ((operatorCrossEntropy ρ ρ).toReal : EReal)

noncomputable def manuscriptRelativeEntropyOfEntanglement (ρ : Operator) : EReal :=
  sInf ((manuscriptRelativeEntropy ρ) '' {A : Operator | isSeparable A})

theorem manuscriptRelativeEntropyOfEntanglement_eq_minimizer {ρ A : Operator}
    (hA : isSeparable A) (hmin : IsMinOn (operatorCrossEntropy ρ)
      {S : Operator | isSeparable S} A) :
    manuscriptRelativeEntropyOfEntanglement ρ = manuscriptRelativeEntropy ρ A := by
  apply le_antisymm
  · exact sInf_le ⟨A,hA,rfl⟩
  · apply le_sInf
    rintro _ ⟨B,hB,rfl⟩
    exact EReal.sub_le_sub (hmin hB) le_rfl

/-- The self cross-entropy is exactly the finite von Neumann entropy,
including zero eigenvalues under the (0\log 0=0) convention. -/
theorem manuscript_self_crossEntropy_spectral {ρ : Operator}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    operatorCrossEntropy ρ ρ =
      ((∑ i : Basis, -Real.log (hρ.isHermitian.eigenvalues i) *
        hρ.isHermitian.eigenvalues i : ℝ) : EReal) := by
  let q := pauliCoordinates ρ
  have he : affineState pauliBasis q = ρ :=
    affinePauli_reconstruct (hermitian_iff_matrix.mpr hρ.isHermitian) htr
  let hA := hermitian_iff_matrix.mp (affinePauli_hermitian q)
  let U := hA.eigenvectorUnitary
  let d := hA.eigenvalues
  have hdiag : (U : Operator)ᴴ * ρ * (U : Operator) =
      diagonal (fun i => (d i : ℂ)) := by
    rw [← he]
    have hh := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hh
    change (U : Operator)ᴴ * affineState pauliBasis q * (U : Operator) =
      diagonal (RCLike.ofReal ∘ d)
    simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using hh
  have hz (i : Basis) (hi : d i = 0) : (((U : Operator)ᴴ * ρ * (U : Operator) : Operator) i i).re = 0 := by
    rw [hdiag, Matrix.diagonal_apply_eq,Complex.ofReal_re,hi]
  have hdens : isDensity (affineState pauliBasis q) := by
    rw [he]
    exact ⟨positiveSemidefinite_iff_matrix.mpr hρ,htr⟩
  change extendedEntropyObjective ρ q = _
  rw [extendedEntropy_finite_of_zero_kernel_weights hρ hdens hA hz]
  change ((∑ i, -Real.log (d i) * (((U : Operator)ᴴ * ρ * (U : Operator)) i i).re : ℝ) : EReal) = _
  rw [hdiag]
  have hspec (i : Basis) : d i = hρ.isHermitian.eigenvalues i := by
    change hA.eigenvalues i = _
    congr 1
  simp only [Matrix.diagonal_apply_eq,Complex.ofReal_re,hspec]

#print axioms manuscriptRelativeEntropyOfEntanglement_eq_minimizer
#print axioms manuscript_self_crossEntropy_spectral
end Vienna08
