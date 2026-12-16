module
public import Vienna08.DifferentialTensorProduct
public import Vienna08.MatrixRelationSpecialization

@[expose] public section
open Matrix
open scoped TensorProduct
namespace Vienna08

variable {K F E I : Type*} [Field K] [Field F] [Field E] [Algebra F E]
  [Algebra K E] [Algebra K (E ⊗[F] E)]
  [Fintype I] [DecidableEq I]

/-- Every base-field automorphism acts on the tensor ratio, preserving
all its constant-field polynomial relations under evaluation. -/
theorem PV_ratio_specialization_of_automorphism
    (Y Yinv : Matrix I I E) (hI : Yinv*Y=1) (σ : E ≃ₐ[F] E)
    (P : Matrix I I K) (hσ : Y.map σ=Y*P.map (algebraMap K E))
    (hK : algebraMap K (E ⊗[F] E) =
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E).toRingHom.comp (algebraMap K E))
    (p : MvPolynomial (I×I) K)
    (hp : p.eval₂ (algebraMap K (E ⊗[F] E))
      (fun k : I×I => (Yinv.map (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E) *
        Y.map (Algebra.TensorProduct.includeRight : E →ₐ[F] E ⊗[F] E)) k.1 k.2) = 0) :
    MvPolynomial.eval (fun k : I×I => P k.1 k.2) p = 0 := by
  let L : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeLeft
  let R : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeRight
  let Φ : E ⊗[F] E →ₐ[F] E := tensorAlgLiftSameBase (AlgHom.id F E) σ.toAlgHom
  have hL (a : E) : Φ (L a) = a := by
    change Φ (a ⊗ₜ[F] (1:E)) = a
    simp only [Φ,tensorAlgLiftSameBase_tmul,AlgHom.id_apply,map_one,mul_one]
  have hR (a : E) : Φ (R a) = σ a := by
    change Φ ((1:E) ⊗ₜ[F] a) = σ a
    rw [show Φ ((1:E) ⊗ₜ[F] a) = (1:E) * σ a by
      exact tensorAlgLiftSameBase_tmul (AlgHom.id F E) σ.toAlgHom 1 a,one_mul]
  have hs : (Φ.toRingHom.comp (algebraMap K (E ⊗[F] E))) = algebraMap K E := by
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply,hK,RingHom.comp_apply]
    change Φ (L (algebraMap K E a))=_
    exact hL _
  have hV : (Yinv.map L * Y.map R).map Φ = P.map (algebraMap K E) := by
    have hV₁ : (Yinv.map L).map Φ=Yinv := by ext i j; exact hL _
    have hV₂ : (Y.map R).map Φ=Y.map σ := by ext i j; exact hR _
    change (_ : Matrix I I (E ⊗[F] E)).map Φ.toRingHom = _
    rw [Matrix.map_mul]
    change (Yinv.map L).map Φ * (Y.map R).map Φ = _
    rw [hV₁,hV₂,hσ,← Matrix.mul_assoc,hI,Matrix.one_mul]
  apply (algebraMap K E).injective
  change (algebraMap K E) (p.eval₂ (RingHom.id K) (fun k : I×I => P k.1 k.2)) = _
  rw [map_zero,MvPolynomial.hom_eval₂,RingHom.comp_id]
  let v : I×I → E ⊗[F] E := fun k => (Yinv.map L*Y.map R) k.1 k.2
  have h0 : Φ.toRingHom (p.eval₂ (algebraMap K (E ⊗[F] E)) v) = 0 := by
    exact (congrArg Φ.toRingHom hp).trans (map_zero _)
  have h1 := MvPolynomial.hom_eval₂ p (algebraMap K (E ⊗[F] E)) Φ.toRingHom v
  rw [h0,hs] at h1
  have hv : (fun i => Φ.toRingHom (v i)) = fun k : I×I => algebraMap K E (P k.1 k.2) := by
    funext k
    exact congrArg (fun M : Matrix I I E => M k.1 k.2) hV
  rw [hv] at h1
  exact h1.symm

#print axioms PV_ratio_specialization_of_automorphism
end Vienna08
