module
public import Vienna08.MatrixRelationSpecialization
public import Vienna08.GeneratedFormalOrbitArc
public import Vienna08.FormalMatrixFirstOrder

@[expose] public section
open Matrix
open scoped PowerSeries
namespace Vienna08

variable {K F E B I : Type*} [Field K] [Field F] [Field E] [CommRing B]
  [Fintype I] [DecidableEq I] [Algebra F E] [Algebra K E] [Algebra E B] [Algebra K B]
  [IsScalarTower K E B] [Differential E] [Differential B] [DifferentialAlgebra E B]

/-- An actual centered matrix subgroup arc preserving the constant
relations of the tensor ratio acts on the generated differential field
at the level of formal power-series substitution. -/
theorem PV_generated_formal_matrix_arc
    (r : E →+* B) (hle : (algebraMap E B).comp (algebraMap F E) = r.comp (algebraMap F E))
    (Y : Matrix I I E) (V : Matrix I I B) (W : Matrix I I E⟦X⟧)
    (hV : Y.map (algebraMap E B)*V = Y.map r)
    (hW : formalMatrixConst W = 1)
    (hcV : ∀ i j, Differential.deriv (V i j)=0)
    (hc : ∀ a : E, Differential.deriv a=0 → a ∈ (algebraMap K E).range)
    (h : ∀ p : MvPolynomial (I×I) K,
      p.eval₂ (algebraMap K B) (fun k : I×I => V k.1 k.2) = 0 →
      p.eval₂ (algebraMap K E⟦X⟧) (fun k : I×I => W k.1 k.2) = 0) :
    let L := IntermediateField.adjoin F (Set.range fun k : I×I => Y k.1 k.2)
    ∃ e : L →+* E⟦X⟧, (∀ q : L, PowerSeries.constantCoeff (e q)=q.val) ∧
      (∀ a : F, e (algebraMap F L a)=PowerSeries.C (algebraMap F E a)) ∧
      ∀ k : I×I, e ⟨Y k.1 k.2,IntermediateField.subset_adjoin F _ ⟨k,rfl⟩⟩ =
        (Y.map PowerSeries.C*W) k.1 k.2 := by
  let X := Y.map (PowerSeries.C : E →+* E⟦X⟧) * W
  have hX : formalMatrixConst X = Y := by
    simp [X,formalMatrixConst_mul,hW]
  apply generated_formal_orbit_arc (K:=F) (E:=E)
  · intro k
    exact congrArg (fun M : Matrix I I E => M k.1 k.2) hX
  · intro p hp
    exact matrixRelation_specialization_of_constant_ratio
      (T:=E⟦X⟧) r hle Y V W hV hcV hc h p hp

#print axioms PV_generated_formal_matrix_arc
end Vienna08
