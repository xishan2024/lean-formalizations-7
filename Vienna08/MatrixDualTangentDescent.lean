module
public import Vienna08.MatrixReducedVanishingIdeal
public import Vienna08.DualNumberPolynomialFirstVariation
public import Vienna08.ScalarExtensionConstraintDescent
public import Vienna08.MatrixTangentExponential
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
open Matrix
open scoped DualNumber
namespace Vienna08

variable {B E I : Type*} [CommRing B] [IsReduced B] [Algebra ℂ B]
  [Field E] [Algebra ℂ E] [Fintype I] [DecidableEq I]

def ratioPolynomialPointSet (V : Matrix I I B) : Set (Matrix I I ℂ) :=
  {P | IsUnit P ∧ ∀ q : MvPolynomial (I×I) ℂ,
      MvPolynomial.aeval (fun k : I×I => V k.1 k.2) q=0 →
      MvPolynomial.eval (fun k : I×I => P k.1 k.2) q=0}

def matrixPolynomialTangent (G : Set (Matrix I I ℂ)) (A : Matrix I I ℂ) : Prop :=
  ∀ p ∈ matrixPolynomialVanishing G, HasDerivAt
    (fun t : ℂ => MvPolynomial.eval (fun k : I×I => ((1 : Matrix I I ℂ)+t • A) k.1 k.2) p) 0 0

/-- The dual tangent of a reduced, invertible coordinate matrix descends
to a finite linear combination of genuine complex polynomial tangents. -/
theorem matrix_dualTangent_descent (V Vi : Matrix I I B) (hV : V*Vi=1)
    (W : Matrix I I E)
    (hW : ∀ p : MvPolynomial (I×I) ℂ, MvPolynomial.aeval (fun k : I×I => V k.1 k.2) p=0 →
      p.eval₂ ((algebraMap E E[ε]).comp (algebraMap ℂ E))
        (fun k : I×I => (⟨(1 : Matrix I I E) k.1 k.2,W k.1 k.2⟩ : E[ε])) = 0) :
    ∃ (A : Finset (Module.Basis.ofVectorSpaceIndex ℂ E)) (a : Module.Basis.ofVectorSpaceIndex ℂ E → E)
      (U : Module.Basis.ofVectorSpaceIndex ℂ E → Matrix I I ℂ),
      (∀ j, matrixPolynomialTangent (ratioPolynomialPointSet V) (U j)) ∧
      ∀ i k, W i k=∑ j ∈ A, a j * algebraMap ℂ E (U j i k) := by
  classical
  let G := ratioPolynomialPointSet V
  let z : I×I → ℂ := fun k => (1 : Matrix I I ℂ) k.1 k.2
  let w : I×I → E := fun k => W k.1 k.2
  choose c hDerivative hDual using
    (fun p : MvPolynomial (I×I) ℂ => polynomial_firstVariation_coefficients (E:=E) z p)
  have hz (k : I×I) : algebraMap ℂ E (z k) = (1 : Matrix I I E) k.1 k.2 := by
    by_cases h : k.1=k.2 <;> simp [z,Matrix.one_apply,h]
  let S : Set ((I×I) → ℂ) := c '' matrixPolynomialVanishing G
  have hw : ∀ q ∈ S, ∑ i, algebraMap ℂ E (q i)*w i=0 := by
    rintro _ ⟨p,hp,rfl⟩
    have hv : MvPolynomial.aeval (fun k : I×I => V k.1 k.2) p=0 :=
      matrix_reduced_invertible_points_vanishing V Vi hV p (fun P hP hq => hp P ⟨hP,hq⟩)
    have hd := (hDual p w).2
    simp only [hz] at hd
    rw [hW p hv] at hd
    exact hd.symm
  obtain ⟨A,a,u,hu,huW⟩ := scalarExtension_constraint_descent S w hw
  refine ⟨A,a,fun r i j => u r (i,j), ?_, fun i j => huW (i,j)⟩
  intro r p hp
  have h0 := hu r (c p) ⟨p,hp,rfl⟩
  convert hDerivative p (u r) using 1
  · funext t
    congr 1
  · exact h0.symm

#print axioms matrix_dualTangent_descent
end Vienna08
