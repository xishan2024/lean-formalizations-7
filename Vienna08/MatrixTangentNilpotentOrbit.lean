module
public import Vienna08.MatrixTangentExponential
public import Vienna08.MatrixPolynomialConjugation
public import Vienna08.MatrixJordanOrbitForm

@[expose] public section
open Matrix Filter NormedSpace
open scoped Topology
namespace Vienna08
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every equation of the zero locus vanishes on the algebraic additive
subgroup obtained from the nilpotent summand of a tangent matrix. The
conjugating matrices are shared by all equations. -/
theorem matrixTangent_nilpotent_orbit_equations
    (G : Set (Matrix I I ℂ)) (h1 : 1 ∈ G)
    (hG : ∀ M ∈ G, ∀ N ∈ G, M*N ∈ G) (A : Matrix I I ℂ)
    (htan : ∀ p ∈ matrixPolynomialVanishing G,
      HasDerivAt (fun t : ℂ => MvPolynomial.eval (fun k : I×I =>
        ((1 : Matrix I I ℂ) + t • A) k.1 k.2) p) 0 0) :
    ∃ (P Q : Matrix I I ℂ) (a : I → ℂ) (N : Matrix I I ℂ),
      P*Q=1 ∧ Q*P=1 ∧ IsNilpotent N ∧ Commute (diagonal a) N ∧
      A=P*(diagonal a+N)*Q ∧
      ∀ p ∈ matrixPolynomialVanishing G, ∀ t : ℂ,
        MvPolynomial.eval (fun k : I×I => exp (t • (P*N*Q)) k.1 k.2) p = 0 := by
  obtain ⟨P,Q,a,N,hPQ,hQP,hN,hC,hA⟩ := matrix_exists_jordan_orbitForm A
  obtain ⟨m,hm⟩ := hN
  refine ⟨P,Q,a,N,hPQ,hQP,⟨m,hm⟩,hC,hA,fun p hp t => ?_⟩
  have h := matrixTangent_exponential_local_polynomial G h1 hG A htan hp
  have h' : ∀ᶠ s in 𝓝[≠] ((0 : ℝ) : ℂ),
      MvPolynomial.eval (fun k : I×I => exp (s • (diagonal a+N)) k.1 k.2)
        (matrixPolynomialConjugate P Q p)=0 := by
    simp only [Complex.ofReal_zero]
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
    rw [matrixPolynomialConjugate_eval,← matrix_exp_conj_of_inverse _ _ _ hPQ hQP,hA] at *
    exact hs
  obtain ⟨hAdd,_⟩ := split_matrix_exponential_polynomial_membership
    (matrixPolynomialConjugate P Q p) a N hC hm 0 h'
  have hAdd' := hAdd t
  rw [matrixPolynomialConjugate_eval,← matrix_exp_conj_of_inverse _ _ _ hPQ hQP] at hAdd'
  exact hAdd'

#print axioms matrixTangent_nilpotent_orbit_equations
end Vienna08
