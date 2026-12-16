module
public import Vienna08.RelativeDerivationDualTensor
public import Vienna08.PVRatioSpecialization
public import Vienna08.DifferentialFundamentalMatrixRatio

@[expose] public section
open Matrix
open scoped TensorProduct DualNumber
namespace Vienna08

variable {K F E I : Type*} [Field K] [Field F] [Field E] [Algebra F E] [Algebra K E]
  [Algebra K (E ⊗[F] E)] [Fintype I] [DecidableEq I]

/-- The actual relative derivative of a fundamental matrix gives a
dual-number point of every equation of its tensor ratio, based at one. -/
theorem PV_relativeTangentPoint
    (Y Yinv : Matrix I I E) (hI : Yinv*Y=1)
    (D : Derivation ℤ E E) (hD : ∀ a : F,D (algebraMap F E a)=0)
    (hK : algebraMap K (E ⊗[F] E) =
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E).toRingHom.comp (algebraMap K E))
    (p : MvPolynomial (I×I) K)
    (hp : p.eval₂ (algebraMap K (E ⊗[F] E))
      (fun k : I×I => (Yinv.map (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E) *
        Y.map (Algebra.TensorProduct.includeRight : E →ₐ[F] E ⊗[F] E)) k.1 k.2) = 0) :
    p.eval₂ ((algebraMap E E[ε]).comp (algebraMap K E))
      (fun k : I×I => (⟨(1 : Matrix I I E) k.1 k.2,
        (Yinv * differentialMatrix D Y) k.1 k.2⟩ : E[ε])) = 0 := by
  let l : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeLeft
  let r : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeRight
  let Φ := relativeDerivationTensorPoint D hD
  let V := Yinv.map l * Y.map r
  have hΦ (a : E) : Φ (l a) = algebraMap E E[ε] a := Φ.commutes a
  have hc : Φ.toRingHom.comp (algebraMap K (E ⊗[F] E)) =
      (algebraMap E E[ε]).comp (algebraMap K E) := by
    rw [hK]
    apply RingHom.ext
    intro a
    exact hΦ _
  have hV (i j : I) : Φ (V i j) =
      (⟨(1 : Matrix I I E) i j,(Yinv * differentialMatrix D Y) i j⟩ : E[ε]) := by
    have hentry (k : I) : l (Yinv i k) * r (Y k j) =
        (Yinv i k) ⊗ₜ[F] (Y k j) := by
      change ((Yinv i k) ⊗ₜ[F] (1:E)) * ((1:E) ⊗ₜ[F] (Y k j)) = _
      simp
    have hsum : Φ (V i j) = ∑ k, Φ ((Yinv i k) ⊗ₜ[F] (Y k j)) := by
      change Φ ((Yinv.map l * Y.map r) i j) = _
      rw [Matrix.mul_apply,map_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg Φ (hentry k)
    rw [hsum]
    ext
    · have hh : (∑ k, Φ ((Yinv i k) ⊗ₜ[F] (Y k j))).fst = (Yinv*Y) i j := by
        rw [TrivSqZeroExt.fst_sum,Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun k _ => (relativeDerivationTensorPoint_tmul D hD _ _).1)
      exact hh.trans (congrArg (fun M : Matrix I I E => M i j) hI)
    · rw [TrivSqZeroExt.snd_sum,Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun k _ => (relativeDerivationTensorPoint_tmul D hD _ _).2)
  have h₀ : Φ.toRingHom (p.eval₂ (algebraMap K (E ⊗[F] E)) (fun k : I×I => V k.1 k.2)) = 0 :=
    (congrArg Φ.toRingHom hp).trans (map_zero _)
  have h₁ := MvPolynomial.hom_eval₂ p (algebraMap K (E ⊗[F] E)) Φ.toRingHom
    (fun k : I×I => V k.1 k.2)
  rw [h₀,hc] at h₁
  have hw : (fun k : I×I => Φ.toRingHom (V k.1 k.2)) = (fun k : I×I =>
      (⟨(1 : Matrix I I E) k.1 k.2,(Yinv*differentialMatrix D Y) k.1 k.2⟩ : E[ε])) :=
    funext (fun k => hV k.1 k.2)
  rw [hw] at h₁
  exact h₁.symm

#print axioms PV_relativeTangentPoint
end Vienna08
