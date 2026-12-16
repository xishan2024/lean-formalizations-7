module
public import Vienna08.DifferentialPolynomialSpecialization
public import Mathlib.Data.Matrix.Mul

@[expose] public section
open Matrix
open scoped BigOperators
namespace Vienna08

variable {F E B I : Type*} [CommRing F] [CommRing E] [CommRing B] [Fintype I]

/-- Transform a relation on the fundamental solution entries by
right-changing the fundamental solution's matrix coordinates. -/
noncomputable def matrixRelationRightChange
    (f : F →+* E) (Y : Matrix I I E) :
    MvPolynomial (I×I) F →+* MvPolynomial (I×I) E :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp f)
    (fun k => ∑ j, MvPolynomial.C (Y k.1 j) * MvPolynomial.X (j,k.2))

theorem matrixRelationRightChange_eval
    (f : F →+* E) (g : E →+* B) (Y : Matrix I I E) (Q : Matrix I I B)
    (p : MvPolynomial (I×I) F) :
    (matrixRelationRightChange f Y p).eval₂ g (fun k : I×I => Q k.1 k.2) =
      p.eval₂ (g.comp f) (fun k : I×I => (Y.map g * Q) k.1 k.2) := by
  have h : (MvPolynomial.eval₂Hom g (fun k : I×I => Q k.1 k.2)).comp
      (matrixRelationRightChange f Y) =
        MvPolynomial.eval₂Hom (g.comp f) (fun k : I×I => (Y.map g * Q) k.1 k.2) := by
    ext a <;> simp [matrixRelationRightChange,Matrix.mul_apply]
  exact RingHom.congr_fun h p

/-- Specialization of a matrix ratio in the tensor coordinate algebra sends
every relation of the original fundamental matrix to a valid relation of
the right-translated matrix. -/
theorem matrixRelation_specialization_of_constant_ratio
    {K F E B T I : Type*} [Field K] [Field F] [Field E] [CommRing B] [CommRing T]
    [Fintype I] [Algebra F E] [Algebra K E] [Algebra E B] [Algebra E T] [Algebra K B]
    [Algebra K T] [IsScalarTower K E B] [IsScalarTower K E T]
    [Differential E] [Differential B] [DifferentialAlgebra E B]
    (r : E →+* B) (hle : (algebraMap E B).comp (algebraMap F E) = r.comp (algebraMap F E))
    (Y : Matrix I I E) (V : Matrix I I B) (W : Matrix I I T)
    (hV : Y.map (algebraMap E B)*V = Y.map r)
    (hcV : ∀ i j, (Differential.deriv (V i j))=0)
    (hc : ∀ a : E, Differential.deriv a=0 → a ∈ (algebraMap K E).range)
    (h : ∀ p : MvPolynomial (I×I) K,
      p.eval₂ (algebraMap K B) (fun k : I×I => V k.1 k.2) = 0 →
      p.eval₂ (algebraMap K T) (fun k : I×I => W k.1 k.2) = 0)
    (p : MvPolynomial (I×I) F) (hp : p.eval₂ (algebraMap F E) (fun k : I×I => Y k.1 k.2)=0) :
    p.eval₂ ((algebraMap E T).comp (algebraMap F E))
      (fun k : I×I => (Y.map (algebraMap E T)*W) k.1 k.2)=0 := by
  rw [← matrixRelationRightChange_eval]
  apply differential_polynomial_specialization
    (fun k : I×I => V k.1 k.2) (fun k : I×I => W k.1 k.2) (fun k => hcV k.1 k.2) hc h
  rw [matrixRelationRightChange_eval,hV,hle]
  have hr : r (p.eval₂ (algebraMap F E) (fun k : I×I => Y k.1 k.2)) =
      p.eval₂ (r.comp (algebraMap F E)) (fun k : I×I => (Y.map r) k.1 k.2) := by
    exact MvPolynomial.hom_eval₂ _ _ _ _
  rw [← hr,hp,map_zero]

#print axioms matrixRelation_specialization_of_constant_ratio
end Vienna08
