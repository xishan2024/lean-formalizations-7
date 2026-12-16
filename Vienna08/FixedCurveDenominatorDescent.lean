module
public import Vienna08.InvariantFiniteSupportDescent
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
namespace Vienna08

variable {K F C A H J : Type*} [Field K] [Field F] [IsAlgClosed K] [IsAlgClosed F] [Algebra K F]
  [Field C] [Algebra K C] [CommRing A] [IsDomain A] [Algebra F A]
  [Field H] [Algebra A H] [IsFractionRing A H]

/-- Over the scalar extension of a fixed function field, a fraction
transforming by scalar-affine changes has a denominator in the fixed
field. Such a denominator is a unit, so the fraction already belongs
to the scalar-extension algebra. -/
theorem fixedCurve_affine_fraction_in_coordinateRing
    (B : Module.Basis J F A) (aC : C →+* A) (c : J → C)
    (hc : ∀ i,B i=aC (c i))
    (haC : ∀ k : K,aC (algebraMap K C k)=algebraMap F A (algebraMap K F k))
    (σA : (F ≃ₐ[K] F) → A ≃+* A)
    (σH : (F ≃ₐ[K] F) → H ≃+* H)
    (hB : ∀ σ x, B.repr (σA σ x)=Finsupp.mapRange σ (map_zero σ) (B.repr x))
    (hcomm : ∀ σ x, σH σ (algebraMap A H x)=algebraMap A H (σA σ x))
    (z : H)
    (hz : ∀ σ, ∃ u v : F, u≠0 ∧
      σH σ z = algebraMap A H (algebraMap F A u)*z + algebraMap A H (algebraMap F A v)) :
    z ∈ (algebraMap A H).range := by
  classical
  let j := algebraMap A H
  let D : Submodule F A :=
    { carrier := {x | j x*z ∈ j.range}
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        rintro x y ⟨b,hx⟩ ⟨d,hy⟩
        exact ⟨b+d,by rw [map_add,map_add,add_mul,hx,hy]⟩
      smul_mem' := fun u x ⟨b,hx⟩ => ⟨u • b,by
        simp only [Algebra.smul_def,map_mul,hx,← mul_assoc]⟩ }
  have hD : ∃ x ∈ D,x≠0 := by
    obtain ⟨x,y,hy,h⟩ := IsFractionRing.div_surjective A z
    have hy0 : y≠0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
    refine ⟨y,⟨x,?_⟩,hy0⟩
    have hjy : j y≠0 := fun he => hy0 (IsFractionRing.injective A H (he.trans (map_zero j).symm))
    change j x / j y = z at h
    rw [← h,mul_comm,div_mul_cancel₀ _ hjy]
  have hdInv (σ : F ≃ₐ[K] F) (x : A) (hx : x ∈ D) : σA σ x ∈ D := by
    obtain ⟨d,hd⟩ := hx
    obtain ⟨u,v,hu,hz'⟩ := hz σ
    have hh := congrArg (σH σ) hd
    change σH σ (algebraMap A H d) = σH σ (algebraMap A H x * z) at hh
    rw [map_mul,hcomm,hcomm,hz'] at hh
    refine ⟨algebraMap F A u⁻¹ * (σA σ d-σA σ x*algebraMap F A v),?_⟩
    change j (algebraMap F A u⁻¹ * (σA σ d-σA σ x*algebraMap F A v)) = j (σA σ x)*z
    change j (σA σ d) = j (σA σ x) *
      (j (algebraMap F A u)*z+j (algebraMap F A v)) at hh
    have hu' : j (algebraMap F A u)≠0 := (map_ne_zero (j.comp (algebraMap F A))).mpr hu
    have hinv : j (algebraMap F A u⁻¹)=(j (algebraMap F A u))⁻¹ :=
      map_inv₀ (j.comp (algebraMap F A)) u
    rw [map_mul,map_sub,map_mul,hh,hinv,mul_add,add_sub_cancel_right]
    field_simp
    <;> ring
  let V := D.map B.repr.toLinearMap
  have hV : ∃ k ∈ V,k≠0 := by
    obtain ⟨x,hx,hx0⟩ := hD
    exact ⟨B.repr x,⟨x,hx,rfl⟩,fun h => hx0 (B.repr.injective (h.trans (map_zero B.repr).symm))⟩
  have hvInv (σ : F ≃ₐ[K] F) (w : J →₀ F) (hw : w∈V) :
      Finsupp.mapRange σ (map_zero σ) w ∈ V := by
    obtain ⟨x,hx,rfl⟩ := hw
    exact ⟨σA σ x,hdInv σ x hx,hB σ x⟩
  obtain ⟨w,hw,hw0,hcoeff⟩ := invariantFiniteSupport_has_fixed_vector (K:=K) V hvInv hV
  choose g hg using hcoeff
  obtain ⟨x,hx,hX⟩ := hw
  have hxNZ : x≠0 := fun h => hw0 (hX.symm.trans (h ▸ map_zero _))
  let d : C := ∑ i ∈ w.support, algebraMap K C (g i)*c i
  have hd : aC d = x := by
    have h := B.linearCombination_repr x
    change B.repr x = w at hX
    rw [hX,Finsupp.linearCombination_apply] at h
    change (∑ i ∈ w.support, w i • B i) = x at h
    rw [← h]
    simp only [d,map_sum,map_mul,haC,hc,Algebra.smul_def,hg]
  have hd0 : d≠0 := fun h => hxNZ (hd.symm.trans (h ▸ map_zero aC))
  obtain ⟨t,ht⟩ := hx
  change j t = j x*z at ht
  refine ⟨aC d⁻¹*t,?_⟩
  have hx' : j x≠0 := fun he => hxNZ (IsFractionRing.injective A H (he.trans (map_zero j).symm))
  have hjinv : j (aC d⁻¹)*j x=1 := by
    rw [← map_mul,← hd,← map_mul,inv_mul_cancel₀ hd0,map_one,map_one]
  rw [map_mul,ht,← mul_assoc,hjinv,one_mul]

#print axioms fixedCurve_affine_fraction_in_coordinateRing
end Vienna08
