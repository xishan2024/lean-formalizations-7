module
public import Vienna08.FixedCurveScalarNormalization
public import Vienna08.TensorFieldGeometricDomain

@[expose] public section
open scoped TensorProduct
namespace Vienna08
set_option maxHeartbeats 1200000

variable {K F C H : Type*} [Field K] [Field F] [Field C] [IsAlgClosed K] [IsAlgClosed F]
  [Algebra K F] [Algebra K C] [Field H] [Algebra (F ⊗[K] C) H] [IsFractionRing (F ⊗[K] C) H]

noncomputable def fixedCurve_coordinateAutomorphism (σ : F ≃ₐ[K] F) :
    (F ⊗[K] C) ≃+* (F ⊗[K] C) :=
  (Algebra.TensorProduct.congr σ (AlgEquiv.refl : C ≃ₐ[K] C)).toRingEquiv

noncomputable def fixedCurve_fractionAutomorphism (σ : F ≃ₐ[K] F) : H ≃+* H :=
  IsFractionRing.ringEquivOfRingEquiv (fixedCurve_coordinateAutomorphism (C:=C) σ)

theorem fixedCurve_coordinateAutomorphism_repr {J : Type*} (b : Module.Basis J K C)
    (σ : F ≃ₐ[K] F) (x : F ⊗[K] C) :
    (b.baseChange F).repr (fixedCurve_coordinateAutomorphism σ x) =
      Finsupp.mapRange σ (map_zero σ) ((b.baseChange F).repr x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f c =>
    ext j
    change (b.baseChange F).repr (σ f ⊗ₜ[K] c) j = σ ((b.baseChange F).repr (f ⊗ₜ[K] c) j)
    rw [Module.Basis.baseChange_repr_tmul,Module.Basis.baseChange_repr_tmul]
    simp [Algebra.smul_def,AlgEquiv.commutes]
  | add x y hx hy =>
    ext j
    simp only [map_add,Finsupp.add_apply,Finsupp.mapRange_apply]
    exact congrArg₂ (·+·) (DFunLike.congr_fun hx j) (DFunLike.congr_fun hy j)

/-- In the genuine scalar-extension function field, additive and
multiplicative constant ambiguities descend exactly to the original
fixed function field. -/
theorem fixedCurve_fraction_normalize_pair
    (z y : H) (hy : y≠0)
    (hz : ∀ σ : F ≃ₐ[K] F, ∃ u : F, fixedCurve_fractionAutomorphism (C:=C) σ z =
      z+algebraMap (F ⊗[K] C) H (algebraMap F (F ⊗[K] C) u))
    (hY : ∀ σ : F ≃ₐ[K] F, ∃ u : F, fixedCurve_fractionAutomorphism (C:=C) σ y =
      algebraMap (F ⊗[K] C) H (algebraMap F (F ⊗[K] C) u)*y) :
    ∃ a b : F, b≠0 ∧
      z-algebraMap (F ⊗[K] C) H (algebraMap F (F ⊗[K] C) a) ∈
        ((algebraMap (F ⊗[K] C) H).comp
          (Algebra.TensorProduct.includeRight : C →ₐ[K] F ⊗[K] C).toRingHom).range ∧
      algebraMap (F ⊗[K] C) H (algebraMap F (F ⊗[K] C) b)*y ∈
        ((algebraMap (F ⊗[K] C) H).comp
          (Algebra.TensorProduct.includeRight : C →ₐ[K] F ⊗[K] C).toRingHom).range := by
  classical
  let A := F ⊗[K] C
  letI : IsDomain A := tensorFields_isDomain_of_algClosed K F C
  let b := Module.Basis.ofVectorSpace K C
  let B := b.baseChange F
  let j : A →+* H := algebraMap _ _
  let sA := fixedCurve_coordinateAutomorphism (K:=K) (F:=F) (C:=C)
  let sH := fixedCurve_fractionAutomorphism (K:=K) (F:=F) (C:=C) (H:=H)
  let aC : C →+* A := (Algebra.TensorProduct.includeRight : C →ₐ[K] F ⊗[K] C).toRingHom
  have hB (σ : F ≃ₐ[K] F) (x : A) :
      B.repr (sA σ x) = Finsupp.mapRange σ (map_zero σ) (B.repr x) :=
    fixedCurve_coordinateAutomorphism_repr b σ x
  have hBasis (i) : B i=aC (b i) := Module.Basis.baseChange_apply F b i
  have haC (k : K) : aC (algebraMap K C k)=algebraMap F A (algebraMap K F k) := by
    exact ((Algebra.TensorProduct.includeRight : C →ₐ[K] F ⊗[K] C).commutes k).trans (IsScalarTower.algebraMap_apply K F A k)
  have hF (σ : F ≃ₐ[K] F) (u : F) : sA σ (algebraMap F A u)=algebraMap F A (σ u) := by rfl
  have hcomm (σ : F ≃ₐ[K] F) (x : A) : sH σ (j x)=j (sA σ x) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (sA σ) x
  have hY0 (σ : F ≃ₐ[K] F) : ∃ u : F, u≠0 ∧ sH σ y=j (algebraMap F A u)*y := by
    obtain ⟨u,hu⟩ := hY σ
    refine ⟨u,?_,hu⟩
    intro h
    rw [h,map_zero,map_zero,zero_mul] at hu
    exact hy ((sH σ).injective (hu.trans (map_zero _).symm))
  have hrz : z ∈ j.range := fixedCurve_affine_fraction_in_coordinateRing
    B aC b hBasis haC sA sH hB hcomm z (fun σ => by
      obtain ⟨u,hu⟩ := hz σ
      exact ⟨1,u,one_ne_zero,by simpa only [map_one,one_mul] using hu⟩)
  have hry : y ∈ j.range := fixedCurve_affine_fraction_in_coordinateRing
    B aC b hBasis haC sA sH hB hcomm y (fun σ => by
      obtain ⟨u,hu,he⟩ := hY0 σ
      exact ⟨u,0,hu,by simpa only [map_zero,add_zero] using he⟩)
  obtain ⟨z₀,hz₀⟩ := hrz
  obtain ⟨y₀,hy₀⟩ := hry
  have jInj : Function.Injective j := IsFractionRing.injective A H
  have hzA (σ : F ≃ₐ[K] F) : ∃ u : F, sA σ z₀=z₀+algebraMap F A u := by
    obtain ⟨u,hu⟩ := hz σ
    refine ⟨u,jInj ?_⟩
    rw [map_add,← hcomm,hz₀]
    exact hu
  have hyA (σ : F ≃ₐ[K] F) : ∃ u : F, sA σ y₀=algebraMap F A u*y₀ := by
    obtain ⟨u,hu⟩ := hY σ
    refine ⟨u,jInj ?_⟩
    rw [map_mul,← hcomm,hy₀]
    exact hu
  have hy00 : y₀≠0 := fun h => hy (hy₀.symm.trans (h ▸ map_zero j))
  obtain ⟨u,hu⟩ := fixedCurve_additive_normalization B sA hB hF z₀ hzA
  obtain ⟨v,hv,hv'⟩ := fixedCurve_multiplicative_normalization B sA hB hF y₀ hy00 hyA
  obtain ⟨z₁,hz₁⟩ := fixedCurve_coordinate_descends B aC b hBasis haC sA hB hu
  obtain ⟨y₁,hy₁⟩ := fixedCurve_coordinate_descends B aC b hBasis haC sA hB hv'
  refine ⟨u,v,hv,⟨z₁,?_⟩,⟨y₁,?_⟩⟩
  · change j (aC z₁)=z-j (algebraMap F A u)
    rw [hz₁,map_sub,hz₀]
  · change j (aC y₁)=j (algebraMap F A v)*y
    rw [hy₁,map_mul,hy₀]

#print axioms fixedCurve_fraction_normalize_pair
end Vienna08
