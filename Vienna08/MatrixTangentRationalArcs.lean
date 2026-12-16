module
public import Vienna08.FormalComplexOrbitScalarExtension
public import Vienna08.MatrixDualTangentDescent

@[expose] public section
open Matrix
open scoped PowerSeries Differential
namespace Vienna08

variable {E I : Type*} [Field E] [Algebra ℂ E] [Differential E] [Fintype I] [DecidableEq I]

def matrixRationalFormalDirection (G : Set (Matrix I I ℂ)) (W : Matrix I I E⟦X⟧) : Prop :=
    formalMatrixConst W=1 ∧ formalMatrixRational W ∧
    (∀ i j, formalCoefficientDerivation Differential.deriv (W i j)=0) ∧
    ∀ p ∈ matrixPolynomialVanishing G,
      p.eval₂ ((PowerSeries.C : E →+* E⟦X⟧).comp (algebraMap ℂ E))
        (fun k : I×I => W k.1 k.2)=0

/-- For every tangent of the actual matrix equation set there is a
representation by actual rational formal orbit velocities. -/
theorem matrixTangent_rationalFormals
    (hc : ∀ a : ℂ, (algebraMap ℂ E a)′=0)
    (G : Set (Matrix I I ℂ)) (h1 : 1 ∈ G)
    (hG : ∀ P ∈ G, ∀ Q ∈ G, P*Q ∈ G) (A : Matrix I I ℂ)
    (htan : matrixPolynomialTangent G A) :
    ∃ (W : Matrix I I E⟦X⟧) (J : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ))
      (b : Module.Basis.ofVectorSpaceIndex ℚ ℂ → ℂ)
      (U : Module.Basis.ofVectorSpaceIndex ℚ ℂ → Matrix I I E⟦X⟧),
      matrixRationalFormalDirection G W ∧ (∀ j ∈ J, matrixRationalFormalDirection G (U j)) ∧
      A.map (algebraMap ℂ E) = formalMatrixFirst W +
        ∑ j ∈ J, (algebraMap ℂ E (b j)) • formalMatrixFirst (U j) := by
  obtain ⟨P,Q,N,J,b,v,hPQ,hQP,⟨m,hm⟩,he,hN,hT⟩ :=
    matrixTangent_algebraic_directions G h1 hG A htan
  let f := PowerSeries.map (algebraMap ℂ E)
  let W₀ := formalNilpotentMatrixOrbit P Q N (m+2)
  let U₀ (j : Module.Basis.ofVectorSpaceIndex ℚ ℂ) := formalTorusMatrixOrbit P Q (v j)
  have hm' : 1<m+2 := by omega
  have hpow : N^(m+2)=0 := pow_eq_zero_of_le (by omega) hm
  have hId : (1 : Matrix I I ℂ).map (algebraMap ℂ E) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨W₀.map f,J,b,fun j => (U₀ j).map f, ?_,?_,?_⟩
  · refine ⟨?_,formal_complexNilpotent_scalarExtension_rational P Q N _,?_,?_⟩
    · rw [formal_complexOrbit_constCoeff,formalNilpotentMatrixOrbit_const _ _ _ hm' hPQ,hId]
    · exact formal_complexOrbit_differential_consts hc W₀
    · intro p hp
      exact formal_complexOrbit_scalarExtension W₀ p (formalNilpotentMatrixOrbit_equations P Q N hpow hPQ hQP p (hN p hp))
  · intro j hj
    refine ⟨?_,formal_complexTorus_scalarExtension_rational P Q (v j),?_,?_⟩
    · rw [formal_complexOrbit_constCoeff,formalTorusMatrixOrbit_const _ _ _ hPQ,hId]
    · exact formal_complexOrbit_differential_consts hc (U₀ j)
    · intro p hp
      exact formal_complexOrbit_scalarExtension (U₀ j) p
        (formalTorusMatrixOrbit_equations P Q (v j) p (hT j hj p hp))
  · have heW : formalMatrixFirst (W₀.map f) = (P*N*Q).map (algebraMap ℂ E) := by
      rw [formal_complexOrbit_firstCoeff,formalNilpotentMatrixOrbit_first _ _ _ hm']
    have heU (j : Module.Basis.ofVectorSpaceIndex ℚ ℂ) :
        formalMatrixFirst ((U₀ j).map f) =
          (P*diagonal (fun i => (v j i:ℂ))*Q).map (algebraMap ℂ E) := by
      rw [formal_complexOrbit_firstCoeff,formalTorusMatrixOrbit_first]
    rw [heW,he]
    simp only [heU]
    apply Matrix.ext
    intro i k
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.sum_apply,map_add,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change algebraMap ℂ E (b j * (P*diagonal (fun i => (v j i:ℂ))*Q) i k) =
      algebraMap ℂ E (b j) * algebraMap ℂ E ((P*diagonal (fun i => (v j i:ℂ))*Q) i k)
    exact map_mul _ _ _

#print axioms matrixTangent_rationalFormals
end Vienna08
