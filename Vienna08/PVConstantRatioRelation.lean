module
public import Vienna08.PVConstantRatioGroup

@[expose] public section
open Matrix
open scoped TensorProduct
namespace Vienna08

/-- A constant point of the actual Picard–Vessiot ratio ideal preserves
all original matrix relations over the base differential field. -/
theorem PV_constant_ratio_preserves_original_relations
    {K F E I : Type*} [Field K] [Field F] [Field E] [Algebra F E]
    [Algebra K E] [Algebra K (E ⊗[F] E)] 
    [Fintype I] [DecidableEq I] [Differential E] [Differential (E ⊗[F] E)]
    [DifferentialAlgebra E (E ⊗[F] E)]
    (hleft : algebraMap E (E ⊗[F] E) =
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E).toRingHom)
    (hK : algebraMap K (E ⊗[F] E) =
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E).toRingHom.comp (algebraMap K E))
    (Y Yinv : Matrix I I E) (hI : Y*Yinv=1)
    (hcV : ∀ i j, Differential.deriv ((Yinv.map (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E) *
        Y.map (Algebra.TensorProduct.includeRight : E →ₐ[F] E ⊗[F] E)) i j)=0)
    (hc : ∀ a : E, Differential.deriv a=0 → a ∈ (algebraMap K E).range)
    (P : Matrix I I K) (hP : PVConstantRatioPoint (F:=F) Y Yinv P)
    (p : MvPolynomial (I×I) F)
    (hp : p.eval₂ (algebraMap F E) (fun k : I×I => Y k.1 k.2)=0) :
    p.eval₂ (algebraMap F E) (fun k : I×I => (Y*P.map (algebraMap K E)) k.1 k.2)=0 := by
  let l : E →ₐ[F] (E ⊗[F] E) := Algebra.TensorProduct.includeLeft
  let r : E →ₐ[F] (E ⊗[F] E) := Algebra.TensorProduct.includeRight
  let V := Yinv.map l * Y.map r
  have hlr : (algebraMap E (E ⊗[F] E)).comp (algebraMap F E) = r.toRingHom.comp (algebraMap F E) := by
    rw [hleft]
    ext a
    exact (l.commutes a).trans (r.commutes a).symm
  have hV : Y.map (algebraMap E (E ⊗[F] E))*V = Y.map r := by
    rw [hleft]
    change Y.map l * (Yinv.map l * Y.map r) = Y.map r
    rw [← Matrix.mul_assoc]
    have h := congrArg (Matrix.map · l) hI
    change ((Y*Yinv).map l.toRingHom) = (1 : Matrix I I E).map l.toRingHom at h
    rw [Matrix.map_mul,Matrix.map_one] at h <;> try simp
    rw [show Y.map l*Yinv.map l=1 from h,Matrix.one_mul]
  have hh : ∀ q : MvPolynomial (I×I) K,
      q.eval₂ (algebraMap K (E ⊗[F] E)) (fun k : I×I => V k.1 k.2)=0 →
      q.eval₂ (algebraMap K E) (fun k : I×I => (P.map (algebraMap K E)) k.1 k.2)=0 := by
    intro q hq
    have h0 : q.eval₂ (RingHom.id K) (fun k : I×I => P k.1 k.2)=0 := hP q hq
    change q.eval₂ (algebraMap K E) (fun k : I×I => algebraMap K E (P k.1 k.2)) = 0
    simpa only [map_zero,MvPolynomial.hom_eval₂,RingHom.comp_id] using
      congrArg (algebraMap K E) h0
  have h1 := @matrixRelation_specialization_of_constant_ratio K F E (E ⊗[F] E) E I
    _ _ _ _ _ _ _ _ _ _ _ _ (IsScalarTower.of_algebraMap_eq' (hK.trans (congrArg (fun h => h.comp (algebraMap K E)) hleft.symm))) (inferInstance : IsScalarTower K E E) _ _ _
    r.toRingHom hlr Y V (P.map (algebraMap K E)) hV hcV hc hh p hp
  have hYid : Y.map (RingHom.id E) = Y := by ext i j; rfl
  simpa only [Algebra.algebraMap_self,RingHom.id_comp,hYid] using h1

#print axioms PV_constant_ratio_preserves_original_relations
end Vienna08
