module
public import Vienna08.AlgebraicTorusOrbit

@[expose] public section

open Matrix Polynomial Filter
open scoped Topology BigOperators
namespace Vienna08
set_option maxHeartbeats 2000000

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixPolynomialOrbit (P : MvPolynomial (ι × ι) ℂ)
    (N : Matrix ι ι ℂ[X]) : MvPolynomial ι ℂ[X] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
    (fun i => MvPolynomial.C (N i.1 i.2)*MvPolynomial.X i.1) P

theorem matrixPolynomialOrbit_eval (P : MvPolynomial (ι × ι) ℂ)
    (N : Matrix ι ι ℂ[X]) (z : ι → ℂ) (t : ℂ) :
    (matrixPolynomialOrbit P N).eval₂ (evalRingHom t) z =
      MvPolynomial.eval (fun i : ι×ι => (Matrix.diagonal z * N.map (Polynomial.eval t)) i.1 i.2) P := by
  let j := MvPolynomial.eval₂Hom (evalRingHom t) z
  let f := MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
    (fun i : ι×ι => MvPolynomial.C (N i.1 i.2)*MvPolynomial.X i.1)
  let g := MvPolynomial.eval (fun i : ι×ι => (Matrix.diagonal z * N.map (Polynomial.eval t)) i.1 i.2)
  have h : j.comp f=g := by
    ext a i <;>
      simp [j,f,g,MvPolynomial.eval₂Hom_X,MvPolynomial.eval₂Hom_C,Matrix.diagonal_mul,
        Matrix.map_apply,mul_comm]
  exact congrArg (fun k : MvPolynomial (ι×ι) ℂ →+* ℂ => k P) h

/-- All polynomial matrix equations verified on the original exponential
orbit are inherited by the independent additive polynomial-coordinate
orbit. The nilpotent exponential may be inserted as the input polynomial
matrix N. -/
theorem matrixPolynomialOrbit_additive (P : MvPolynomial (ι × ι) ℂ)
    (N : Matrix ι ι ℂ[X]) (u : ℝ) (a : ι → ℂ)
    (h : ∀ᶠ t in 𝓝[≠] (u:ℂ),
      MvPolynomial.eval (fun i : ι×ι =>
        (Matrix.diagonal (fun j => Complex.exp (a j*t))*N.map (Polynomial.eval t)) i.1 i.2) P=0)
    (t : ℂ) :
    MvPolynomial.eval (fun i : ι×ι => (N.map (Polynomial.eval t)) i.1 i.2) P=0 := by
  have he : ∀ᶠ t in 𝓝[≠] (u:ℂ), (matrixPolynomialOrbit P N).eval₂
      (evalRingHom t) (fun i => Complex.exp (a i*t))=0 := by
    simpa only [matrixPolynomialOrbit_eval] using h
  have hh := polynomial_exp_orbit_additive_substitution u (matrixPolynomialOrbit P N) a he t
  rw [matrixPolynomialOrbit_eval] at hh
  simpa only [Matrix.diagonal_one,one_mul] using hh

theorem matrixPolynomialOrbit_multiplicative (P : MvPolynomial (ι × ι) ℂ)
    (N : Matrix ι ι ℂ[X]) (u : ℝ) (a : ι → ℂ)
    (h : ∀ᶠ t in 𝓝[≠] (u:ℂ),
      MvPolynomial.eval (fun i : ι×ι =>
        (Matrix.diagonal (fun j => Complex.exp (a j*t))*N.map (Polynomial.eval t)) i.1 i.2) P=0) :
    ∃ (J : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ))
      (b : Module.Basis.ofVectorSpaceIndex ℚ ℂ → ℂ)
      (v : Module.Basis.ofVectorSpaceIndex ℚ ℂ → ι → ℤ),
      (∀ i, a i=∑ j∈J,b j*(v j i:ℂ)) ∧
      (∀ j∈J, ∀ q : ℂˣ, MvPolynomial.eval (fun i : ι×ι =>
        (Matrix.diagonal (fun i => (↑(q^(v j i)) : ℂ))*N.map (Polynomial.eval 0)) i.1 i.2) P=0) := by
  have he : ∀ᶠ t in 𝓝[≠] (u:ℂ), (matrixPolynomialOrbit P N).eval₂
      (evalRingHom t) (fun i => Complex.exp (a i*t))=0 := by
    simpa only [matrixPolynomialOrbit_eval] using h
  obtain ⟨J,b,v,ha,hv⟩ := polynomial_exp_orbit_multiplicative_substitution u (matrixPolynomialOrbit P N) a he
  exact ⟨J,b,v,ha,fun j hj q => by simpa only [matrixPolynomialOrbit_eval] using hv j hj q⟩

end Matrix
end Vienna08
