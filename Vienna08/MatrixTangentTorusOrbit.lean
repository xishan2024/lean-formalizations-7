module
public import Vienna08.MatrixTangentNilpotentOrbit

@[expose] public section
open Polynomial Matrix Filter NormedSpace
open scoped BigOperators Topology
namespace Vienna08
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A direction picked independently of the tested polynomial preserves
every equation satisfying the exponential path condition. -/
theorem polynomial_exp_orbit_torus_fixed_direction
    {P : MvPolynomial I ℂ[X]} {a : I → ℂ} {v : I → ℤ}
    (hr : ∀ m n : I →₀ ℕ, m.sum (fun i k => (k:ℂ)*a i) =
      n.sum (fun i k => (k:ℂ)*a i) →
      m.sum (fun i k => (k:ℤ)*v i) = n.sum (fun i k => (k:ℤ)*v i))
    (h : ∀ᶠ t in 𝓝[≠] ((0 : ℝ):ℂ), P.eval₂ (evalRingHom t) (fun i => Complex.exp (a i*t))=0)
    (q : ℂˣ) :
    P.eval₂ (evalRingHom 0) (fun i => (↑(q^(v i)) : ℂ))=0 := by
  apply polynomial_exponential_orbit_closure 0 P a _ h _ 0
  intro m n he
  rw [orbitCharacter_unit_zpow,orbitCharacter_unit_zpow,hr m n he]

/-- The common integer torus directions of the semisimple part stay in
all the polynomial equations of the same multiplicative zero locus. -/
theorem matrixTangent_torus_orbit_equations
    (G : Set (Matrix I I ℂ)) (h1 : 1 ∈ G)
    (hG : ∀ M ∈ G, ∀ N ∈ G, M*N ∈ G) (A : Matrix I I ℂ)
    (htan : ∀ p ∈ matrixPolynomialVanishing G,
      HasDerivAt (fun t : ℂ => MvPolynomial.eval (fun k : I×I =>
        ((1 : Matrix I I ℂ) + t • A) k.1 k.2) p) 0 0) :
    ∃ (P Q : Matrix I I ℂ) (a : I → ℂ) (N : Matrix I I ℂ)
      (J : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ))
      (b : Module.Basis.ofVectorSpaceIndex ℚ ℂ → ℂ)
      (v : Module.Basis.ofVectorSpaceIndex ℚ ℂ → I → ℤ),
      P*Q=1 ∧ Q*P=1 ∧ IsNilpotent N ∧ Commute (diagonal a) N ∧
      A=P*(diagonal a+N)*Q ∧
      (∀ i, a i=∑ j∈J,b j*(v j i:ℂ)) ∧
      ∀ j∈J, ∀ p ∈ matrixPolynomialVanishing G, ∀ q : ℂˣ,
        MvPolynomial.eval (fun k : I×I =>
          (P*diagonal (fun i => (↑(q^(v j i)) : ℂ))*Q) k.1 k.2) p = 0 := by
  obtain ⟨P,Q,a,N,hPQ,hQP,hN,hC,hA⟩ := matrix_exists_jordan_orbitForm A
  obtain ⟨m,hm⟩ := hN
  obtain ⟨J,b,v,hv,hr⟩ := exponential_weight_integral_directions a
  refine ⟨P,Q,a,N,J,b,v,hPQ,hQP,⟨m,hm⟩,hC,hA,hv,fun j hj p hp q => ?_⟩
  let p' := matrixPolynomialConjugate P Q p
  let NP := nilpotentExpPolynomial N m
  have hp0 := matrixTangent_exponential_local_polynomial G h1 hG A htan hp
  have hp' : ∀ᶠ s in 𝓝[≠] ((0:ℝ):ℂ), MvPolynomial.eval
      (fun k : I×I => exp (s • (diagonal a+N)) k.1 k.2) p'=0 := by
    simp only [Complex.ofReal_zero]
    filter_upwards [hp0.filter_mono nhdsWithin_le_nhds] with s hs
    dsimp [p']
    rw [matrixPolynomialConjugate_eval, ← matrix_exp_conj_of_inverse _ _ _ hPQ hQP,← hA]
    exact hs
  have hpoly : ∀ᶠ s in 𝓝[≠] ((0:ℝ):ℂ), (matrixPolynomialOrbit p' NP).eval₂
      (evalRingHom s) (fun i => Complex.exp (a i*s))=0 := by
    simpa only [matrixPolynomialOrbit_eval,← diagonal_nilpotent_exp_split a N hC hm,NP] using hp'
  have hT := polynomial_exp_orbit_torus_fixed_direction (hr j hj) hpoly q
  rw [matrixPolynomialOrbit_eval] at hT
  have hN0 : NP.map (Polynomial.eval (0:ℂ))=1 := by
    rw [show NP=nilpotentExpPolynomial N m from rfl,nilpotentExpPolynomial_evaluation N hm,
      zero_smul,exp_zero]
  rw [hN0,mul_one,show p'=matrixPolynomialConjugate P Q p from rfl,
    matrixPolynomialConjugate_eval] at hT
  exact hT

#print axioms matrixTangent_torus_orbit_equations
end Vienna08
