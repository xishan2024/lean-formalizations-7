module
public import Vienna08.PVRatioSpecialization
public import Vienna08.MatrixGeneratedFieldAutomorphism

@[expose] public section
open Matrix
open scoped TensorProduct
namespace Vienna08

variable {K F E I : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E] [Algebra K (E ⊗[F] E)] [Fintype I] [DecidableEq I]

/-- Constant matrix points of the tensor ratio ideal. -/
def PVConstantRatioPoint (Y Yinv : Matrix I I E) (P : Matrix I I K) : Prop :=
  ∀ p : MvPolynomial (I×I) K,
    p.eval₂ (algebraMap K (E ⊗[F] E))
      (fun k : I×I => (Yinv.map (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E) *
        Y.map (Algebra.TensorProduct.includeRight : E →ₐ[F] E ⊗[F] E)) k.1 k.2) = 0 →
    MvPolynomial.eval (fun k : I×I => P k.1 k.2) p = 0

/-- Once the tensor ratio specialization preserves base-field relations,
its invertible constant points are closed under multiplication using
only actual automorphisms of the generated field. -/
theorem PV_constant_ratioPoint_mul (Y Yinv : Matrix I I E) (hI : Yinv*Y=1)
    (hK : algebraMap K (E ⊗[F] E) =
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E).toRingHom.comp (algebraMap K E))
    (hgen : IntermediateField.adjoin F (Set.range (fun k : I×I => Y k.1 k.2))=⊤)
    (hs : ∀ P : Matrix I I K, PVConstantRatioPoint (F:=F) Y Yinv P →
      ∀ p : MvPolynomial (I×I) F,
        p.eval₂ (algebraMap F E) (fun k : I×I => Y k.1 k.2)=0 →
        p.eval₂ (algebraMap F E) (fun k : I×I => (Y*P.map (algebraMap K E)) k.1 k.2)=0)
    (P Q : (Matrix I I K)ˣ)
    (hP : PVConstantRatioPoint (F:=F) Y Yinv (P : Matrix I I K))
    (hQ : PVConstantRatioPoint (F:=F) Y Yinv (Q : Matrix I I K)) :
    PVConstantRatioPoint (F:=F) Y Yinv ((P*Q : (Matrix I I K)ˣ) : Matrix I I K) := by
  have make (U : (Matrix I I K)ˣ) (hU : PVConstantRatioPoint (F:=F) Y Yinv (U : Matrix I I K)) :
      ∃ e : E ≃ₐ[F] E, Y.map e=Y*(U : Matrix I I K).map (algebraMap K E) := by
    let B := (U : Matrix I I K).map (algebraMap K F)
    let Bi := (↑(U⁻¹) : Matrix I I K).map (algebraMap K F)
    have hB : B*Bi=1 := by
      change (U : Matrix I I K).map (algebraMap K F) * (↑(U⁻¹) : Matrix I I K).map
        (algebraMap K F) = 1
      rw [← Matrix.map_mul,Units.mul_inv,Matrix.map_one] <;> simp
    have ht : B.map (algebraMap F E) = (U : Matrix I I K).map (algebraMap K E) := by
      ext i j
      exact (IsScalarTower.algebraMap_apply K F E _).symm
    obtain ⟨e,he⟩ := matrixGeneratedField_automorphism Y B Bi hB hgen (by
      rw [ht]
      exact hs U hU)
    exact ⟨e,he.trans (congrArg (Y*·) ht)⟩
  obtain ⟨e,he⟩ := make P hP
  obtain ⟨f,hf⟩ := make Q hQ
  have hcomp : Y.map (f.trans e) = Y * ((P*Q : (Matrix I I K)ˣ) : Matrix I I K).map
      (algebraMap K E) := by
    change (Y.map f).map e = _
    rw [hf]
    rw [show (Y * ((Q : Matrix I I K).map (algebraMap K E))).map e =
      Y.map e * (((Q : Matrix I I K).map (algebraMap K E))).map e from
      Matrix.map_mul (f:=e.toRingHom)]
    have hfix : ((Q : Matrix I I K).map (algebraMap K E)).map e =
        (Q : Matrix I I K).map (algebraMap K E) := by
      ext i j
      change e (algebraMap K E _) = algebraMap K E _
      rw [IsScalarTower.algebraMap_apply K F E,e.commutes]
    rw [he,hfix,Matrix.mul_assoc,← Matrix.map_mul]
    rfl
  exact fun p hp => PV_ratio_specialization_of_automorphism Y Yinv hI (f.trans e) _ hcomp hK p hp

#print axioms PV_constant_ratioPoint_mul
end Vienna08
