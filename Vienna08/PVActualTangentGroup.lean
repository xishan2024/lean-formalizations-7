module
public import Vienna08.PVFundamentalTensorRatio
public import Vienna08.PVConstantRatioRelation
public import Vienna08.PVRelativeTangentPoint
public import Vienna08.MatrixDualTangentDescent
public import Vienna08.SeparableGeneratedTensorReduced

@[expose] public section
open Matrix
open scoped TensorProduct DualNumber
namespace Vienna08

variable {F E I : Type*} [Field F] [Field E] [CharZero F] [Algebra ℂ F] [Algebra F E]
  [Algebra ℂ E] [IsScalarTower ℂ F E] [Algebra ℂ (E ⊗[F] E)] [Fintype I] [DecidableEq I]
  [Differential F] [Differential E] [DifferentialAlgebra F E] [Algebra.EssFiniteType F E]

/-- The genuine invertible constant ratio points form a multiplicatively
closed algebraic matrix set, with an actual decomposition of the
relative differential tangent into complex tangent directions. -/
theorem PV_actual_tangent_group (A : Matrix I I F) (Y Yinv : Matrix I I E)
    (hL : Y*Yinv=1) (hR : Yinv*Y=1)
    (hY : differentialMatrix Differential.deriv Y = A.map (algebraMap F E)*Y)
    (hgen : IntermediateField.adjoin F (Set.range fun k : I×I => Y k.1 k.2)=⊤)
    (hc : ∀ x : E, Differential.deriv x=0 → x ∈ (algebraMap ℂ E).range)
    (hK : algebraMap ℂ (E ⊗[F] E) =
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E).toRingHom.comp (algebraMap ℂ E))
    (d : Derivation ℤ E E) (hd : ∀ a : F,d (algebraMap F E a)=0) :
    let l : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeLeft
    let r : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeRight
    let V := Yinv.map l * Y.map r
    let G := ratioPolynomialPointSet V
    1 ∈ G ∧ (∀ P ∈ G, ∀ Q ∈ G, P*Q ∈ G) ∧
      ∃ (B : Finset (Module.Basis.ofVectorSpaceIndex ℂ E))
        (a : Module.Basis.ofVectorSpaceIndex ℂ E → E)
        (U : Module.Basis.ofVectorSpaceIndex ℂ E → Matrix I I ℂ),
        (∀ j, matrixPolynomialTangent G (U j)) ∧
        ∀ i k, (Yinv*differentialMatrix d Y) i k =
          ∑ j ∈ B, a j*algebraMap ℂ E (U j i k) := by
  let l : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeLeft
  let r : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeRight
  let V := Yinv.map l * Y.map r
  let G := ratioPolynomialPointSet V
  change 1 ∈ G ∧ _
  have hOl (f : E →ₐ[F] E ⊗[F] E) : Y.map f * Yinv.map f = 1 := by
    have h := congrArg (Matrix.map · f.toRingHom) hL
    rw [Matrix.map_mul,Matrix.map_one] at h <;> try simp
    exact h
  have hOr (f : E →ₐ[F] E ⊗[F] E) : Yinv.map f * Y.map f = 1 := by
    have h := congrArg (Matrix.map · f.toRingHom) hR
    rw [Matrix.map_mul,Matrix.map_one] at h <;> try simp
    exact h
  have hVi : V*(Yinv.map r * Y.map l)=1 := by
    change Yinv.map l * Y.map r * (Yinv.map r * Y.map l)=1
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (Y.map r),hOl,Matrix.one_mul,hOr]
  obtain ⟨D,hD,hDV⟩ := PV_fundamental_tensor_ratio_constant A Y Yinv hL hR hY
  letI : Differential (E ⊗[F] E) := ⟨D⟩
  have hleft : algebraMap E (E ⊗[F] E) = l.toRingHom := rfl
  letI : DifferentialAlgebra E (E ⊗[F] E) := ⟨fun x => (hD x).1⟩
  have hVR (i j : I) : Differential.deriv (V i j)=0 :=
    congrArg (fun M : Matrix I I (E ⊗[F] E) => M i j) hDV
  have hpres (P : Matrix I I ℂ) (hP : PVConstantRatioPoint (F:=F) Y Yinv P) :
      ∀ p : MvPolynomial (I×I) F,
        p.eval₂ (algebraMap F E) (fun k : I×I => Y k.1 k.2)=0 →
        p.eval₂ (algebraMap F E) (fun k : I×I => (Y*P.map (algebraMap ℂ E)) k.1 k.2)=0 :=
    PV_constant_ratio_preserves_original_relations hleft hK Y Yinv hL hVR hc P hP
  refine ⟨?_,?_,?_⟩
  · refine ⟨isUnit_one,?_⟩
    have ho : Y.map (AlgEquiv.refl : E ≃ₐ[F] E) = Y*(1 : Matrix I I ℂ).map (algebraMap ℂ E) := by
      rw [Matrix.map_one] <;> try simp
    exact fun p hp => PV_ratio_specialization_of_automorphism Y Yinv hR AlgEquiv.refl _ ho hK p hp
  · intro P hP Q hQ
    obtain ⟨Pu,rfl⟩ := hP.1
    obtain ⟨Qu,rfl⟩ := hQ.1
    exact ⟨hP.1.mul hQ.1,PV_constant_ratioPoint_mul Y Yinv hR hK hgen hpres Pu Qu hP.2 hQ.2⟩
  · letI : IsReduced (E ⊗[F] E) := separablyGeneratedFieldTensor_isReduced F E E
    apply matrix_dualTangent_descent V _ hVi
    intro p hp
    exact PV_relativeTangentPoint Y Yinv hR d hd hK p hp

#print axioms PV_actual_tangent_group
end Vienna08
