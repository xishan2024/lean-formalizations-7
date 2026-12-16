module
public import Vienna08.MatrixTangentTorusOrbit

@[expose] public section
open Matrix NormedSpace Filter
open scoped BigOperators Topology
namespace Vienna08
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every matrix tangent splits into one nilpotent generator and a finite
linear combination of integral torus generators. The same choices give
algebraic paths satisfying every equation of the zero locus. -/
theorem matrixTangent_algebraic_directions
    (G : Set (Matrix I I ℂ)) (h1 : 1 ∈ G)
    (hG : ∀ M ∈ G, ∀ N ∈ G, M*N ∈ G) (A : Matrix I I ℂ)
    (htan : ∀ p ∈ matrixPolynomialVanishing G,
      HasDerivAt (fun t : ℂ => MvPolynomial.eval (fun k : I×I =>
        ((1 : Matrix I I ℂ) + t • A) k.1 k.2) p) 0 0) :
    ∃ (P Q N : Matrix I I ℂ)
      (J : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ))
      (b : Module.Basis.ofVectorSpaceIndex ℚ ℂ → ℂ)
      (v : Module.Basis.ofVectorSpaceIndex ℚ ℂ → I → ℤ),
      P*Q=1 ∧ Q*P=1 ∧ IsNilpotent N ∧
      A=P*N*Q+∑ j∈J,b j • (P*diagonal (fun i => (v j i:ℂ))*Q) ∧
      (∀ p ∈ matrixPolynomialVanishing G, ∀ t : ℂ,
        MvPolynomial.eval (fun k : I×I => exp (t • (P*N*Q)) k.1 k.2) p = 0) ∧
      ∀ j∈J, ∀ p ∈ matrixPolynomialVanishing G, ∀ q : ℂˣ,
        MvPolynomial.eval (fun k : I×I =>
          (P*diagonal (fun i => (↑(q^(v j i)) : ℂ))*Q) k.1 k.2) p = 0 := by
  obtain ⟨P,Q,a,N,J,b,v,hPQ,hQP,hN,hC,hA,hv,hT⟩ :=
    matrixTangent_torus_orbit_equations G h1 hG A htan
  obtain ⟨m,hm⟩ := hN
  refine ⟨P,Q,N,J,b,v,hPQ,hQP,⟨m,hm⟩,?_,?_,hT⟩
  · have hdiag : diagonal a = ∑ j∈J,b j • diagonal (fun i => (v j i:ℂ)) := by
      ext i k
      by_cases h : i=k
      · subst k; simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hv i
      · simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.diagonal_apply,h]
    rw [hA,hdiag,Matrix.mul_add,Matrix.add_mul,Finset.mul_sum,Finset.sum_mul]
    simp only [Matrix.mul_smul,Matrix.smul_mul,add_comm]
  · intro p hp t
    have h := matrixTangent_exponential_local_polynomial G h1 hG A htan hp
    have h' : ∀ᶠ s in 𝓝[≠] ((0 : ℝ) : ℂ),
        MvPolynomial.eval (fun k : I×I => exp (s • (diagonal a+N)) k.1 k.2)
          (matrixPolynomialConjugate P Q p)=0 := by
      simp only [Complex.ofReal_zero]
      filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
      rw [matrixPolynomialConjugate_eval,← matrix_exp_conj_of_inverse _ _ _ hPQ hQP,← hA]
      exact hs
    obtain ⟨hAdd,_⟩ := split_matrix_exponential_polynomial_membership
      (matrixPolynomialConjugate P Q p) a N hC hm 0 h'
    have hAdd' := hAdd t
    rw [matrixPolynomialConjugate_eval,← matrix_exp_conj_of_inverse _ _ _ hPQ hQP] at hAdd'
    exact hAdd'

#print axioms matrixTangent_algebraic_directions
end Vienna08
