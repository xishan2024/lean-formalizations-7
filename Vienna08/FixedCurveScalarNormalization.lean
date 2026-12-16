module
public import Vienna08.FixedCurveDenominatorDescent

@[expose] public section
namespace Vienna08

variable {K F C A J : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsAlgClosed F]
  [Field C] [Algebra K C] [CommRing A] [IsDomain A] [Algebra F A]

/-- Fixed elements of a scalar extension with a fixed basis descend
to the original coefficient curve. -/
theorem fixedCurve_coordinate_descends
    (B : Module.Basis J F A) (aC : C →+* A) (c : J → C)
    (hc : ∀ i,B i=aC (c i))
    (haC : ∀ k : K,aC (algebraMap K C k)=algebraMap F A (algebraMap K F k))
    (σA : (F ≃ₐ[K] F) → A ≃+* A)
    (hB : ∀ σ x, B.repr (σA σ x)=Finsupp.mapRange σ (map_zero σ) (B.repr x))
    {x : A} (hx : ∀ σ, σA σ x=x) : x ∈ aC.range := by
  classical
  have hf (i : J) (σ : F ≃ₐ[K] F) : σ (B.repr x i) = B.repr x i := by
    have e := congrArg (fun w : J →₀ F => w i) (hB σ x)
    rw [hx] at e
    exact e.symm
  choose g hg using fun i => fixedBy_all_algebraEquiv_is_constant (hf i)
  refine ⟨∑ i ∈ (B.repr x).support, algebraMap K C (g i)*c i,?_⟩
  have hb := B.linearCombination_repr x
  rw [Finsupp.linearCombination_apply] at hb
  calc
    _ = (B.repr x).sum (fun i v => v • B i) := by
      simp only [map_sum,map_mul,haC,hc,Algebra.smul_def,hg,Finsupp.sum]
    _ = x := hb

/-- Scalar additive ambiguity is normalized by any nonzero coordinate
of the identity used as divisor. -/
theorem fixedCurve_additive_normalization
    (B : Module.Basis J F A) (σA : (F ≃ₐ[K] F) → A ≃+* A)
    (hB : ∀ σ x, B.repr (σA σ x)=Finsupp.mapRange σ (map_zero σ) (B.repr x))
    (hF : ∀ σ u, σA σ (algebraMap F A u) = algebraMap F A (σ u))
    (x : A) (hx : ∀ σ, ∃ c : F, σA σ x = x + algebraMap F A c) :
    ∃ u : F, ∀ σ, σA σ (x-algebraMap F A u)=x-algebraMap F A u := by
  classical
  have h1 : B.repr (1 : A) ≠ 0 := fun h => one_ne_zero (B.repr.injective (h.trans (map_zero B.repr).symm))
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr h1
  let f : A →ₗ[F] F := B.coord i
  have hf0 : f 1 ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hf (σ : F ≃ₐ[K] F) (w : A) : σ (f w) = f (σA σ w) :=
    (congrArg (fun g : J →₀ F => g i) (hB σ w)).symm
  have hfF (u : F) : f (algebraMap F A u) = u*f 1 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul,smul_eq_mul]
  let u := f x / f 1
  refine ⟨u,fun σ => ?_⟩
  obtain ⟨c,hc⟩ := hx σ
  have hOne : σ (f 1) = f 1 := by rw [hf,map_one]
  have hu : σ u = u+c := by
    rw [show u = f x / f 1 from rfl,map_div₀,hf σ x,hOne,hc,map_add,hfF]
    change (f x+c*f 1)/f 1=f x/f 1+c
    field_simp
  rw [map_sub,hF,hu,hc,map_add]
  abel

/-- Scalar multiplicative ambiguity is normalized by any nonzero
coordinate of the element. -/
theorem fixedCurve_multiplicative_normalization
    (B : Module.Basis J F A) (σA : (F ≃ₐ[K] F) → A ≃+* A)
    (hB : ∀ σ x, B.repr (σA σ x)=Finsupp.mapRange σ (map_zero σ) (B.repr x))
    (hF : ∀ σ u, σA σ (algebraMap F A u) = algebraMap F A (σ u))
    (x : A) (h0 : x≠0) (hx : ∀ σ, ∃ c : F, σA σ x = algebraMap F A c*x) :
    ∃ u : F, u≠0 ∧ ∀ σ, σA σ (algebraMap F A u*x)=algebraMap F A u*x := by
  classical
  have h1 : B.repr x ≠ 0 := fun h => h0 (B.repr.injective (h.trans (map_zero B.repr).symm))
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr h1
  let f : A →ₗ[F] F := B.coord i
  have hf0 : f x ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hf (σ : F ≃ₐ[K] F) (w : A) : σ (f w) = f (σA σ w) :=
    (congrArg (fun g : J →₀ F => g i) (hB σ w)).symm
  refine ⟨(f x)⁻¹,inv_ne_zero hf0,fun σ => ?_⟩
  obtain ⟨c,hc⟩ := hx σ
  have hcF : σ (f x)=c*f x := by rw [hf,hc,← Algebra.smul_def,map_smul,smul_eq_mul]
  have hc0 : c≠0 := by
    intro h0'
    rw [h0',zero_mul] at hcF
    exact hf0 (σ.injective (hcF.trans (map_zero σ).symm))
  rw [map_mul,hF,map_inv₀,hcF,hc,← mul_assoc,← map_mul]
  have hq : (c*f x)⁻¹*c=(f x)⁻¹ := by field_simp
  rw [hq]

#print axioms fixedCurve_coordinate_descends
#print axioms fixedCurve_additive_normalization
#print axioms fixedCurve_multiplicative_normalization
end Vienna08
