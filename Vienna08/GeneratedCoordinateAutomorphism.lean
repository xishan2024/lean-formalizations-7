module
public import Vienna08.GeneratedFormalOrbitArc
public import Vienna08.NoetherianRingEndomorphism
public import Mathlib.RingTheory.FiniteType

@[expose] public section
namespace Vienna08

variable {F A P : Type*} [CommRing F] [CommRing A] [CommRing P]
  [Algebra F A] [Algebra F P] [IsNoetherianRing A]

/-- Two surjective presentations of a Noetherian coordinate algebra
with the same direction of relation inclusion differ by an automorphism. -/
theorem coordinateAutomorphism_of_two_presentations
    (f g : P →ₐ[F] A) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ p, f p=0 → g p=0) :
    ∃ e : A ≃ₐ[F] A, e.toAlgHom.comp f=g := by
  obtain ⟨u,hu⟩ := ringHom_descend_of_surjective f.toRingHom g.toRingHom hf h
  have hu₀ (p : P) : u (f p) = g p := RingHom.congr_fun hu p
  let a : A →ₐ[F] A :=
    { __ := u
      commutes' := by
        intro x
        have H := hu₀ (algebraMap F P x)
        rwa [f.commutes,g.commutes] at H }
  have hsurj : Function.Surjective a := by
    intro x
    obtain ⟨p,rfl⟩ := hg x
    exact ⟨f p,hu₀ p⟩
  have hinj : Function.Injective a := noetherian_ringEnd_injective_of_surjective u hsurj
  let e := AlgEquiv.ofBijective a ⟨hinj,hsurj⟩
  exact ⟨e,AlgHom.ext hu₀⟩


section Tuple
variable {F E I : Type*} [Field F] [Field E] [Algebra F E] [Finite I]

theorem aeval_tuple_in_generated_ring_surjective (C : Subalgebra F E)
    (x : I → C) (hx : Algebra.adjoin F (Set.range fun i => (x i).val) = C) :
    Function.Surjective (MvPolynomial.aeval (R:=F) x) := by
  intro a
  let y : I → E := fun i => (x i).val
  have H : C.val.comp (MvPolynomial.aeval x) = MvPolynomial.aeval y := by
    ext i; simp [y]
  have ha : (a:E) ∈ (MvPolynomial.aeval (R:=F) y).range := by
    rw [MvPolynomial.aeval_range,hx]
    exact a.property
  obtain ⟨p,hp⟩ := ha
  exact ⟨p,Subtype.ext ((AlgHom.congr_fun H p).trans hp)⟩

/-- A relation-preserving change between two generating tuples of the
same finite-type coordinate ring is an automorphism of that ring. -/
theorem generatedCoordinateAutomorphism_of_tuple_relation
    (x y : I → E)
    (hgen : Algebra.adjoin F (Set.range x) = Algebra.adjoin F (Set.range y))
    (h : ∀ p : MvPolynomial I F, MvPolynomial.aeval x p=0 → MvPolynomial.aeval y p=0) :
    let A := Algebra.adjoin F (Set.range x)
    ∃ e : A ≃ₐ[F] A, ∀ i,
      (e ⟨x i,Algebra.subset_adjoin ⟨i,rfl⟩⟩).val = y i := by
  let A := Algebra.adjoin F (Set.range x)
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing F A
  let X (i : I) : A := ⟨x i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  let Y (i : I) : A := ⟨y i,by
    change y i ∈ Algebra.adjoin F (Set.range x)
    rw [hgen]
    exact Algebra.subset_adjoin ⟨i,rfl⟩⟩
  let f : MvPolynomial I F →ₐ[F] A := MvPolynomial.aeval X
  let g : MvPolynomial I F →ₐ[F] A := MvPolynomial.aeval Y
  have hf : Function.Surjective f := aeval_tuple_in_generated_ring_surjective A X rfl
  have hg : Function.Surjective g := aeval_tuple_in_generated_ring_surjective A Y hgen.symm
  have hX : A.val.comp f = MvPolynomial.aeval x := by ext i; simp [f,X]
  have hY : A.val.comp g = MvPolynomial.aeval y := by ext i; simp [g,Y]
  have hrel (p : MvPolynomial I F) (hp : f p=0) : g p=0 := by
    apply Subtype.ext
    have hx : MvPolynomial.aeval x p = 0 := by
      rw [← hX,AlgHom.comp_apply,hp,map_zero]
    have hy := h p hx
    rwa [← hY,AlgHom.comp_apply] at hy
  obtain ⟨e,he⟩ := coordinateAutomorphism_of_two_presentations f g hf hg hrel
  refine ⟨e,fun i => ?_⟩
  have H := AlgHom.congr_fun he (MvPolynomial.X i)
  change e (f (MvPolynomial.X i)) = g (MvPolynomial.X i) at H
  have H' : e (X i) = Y i := by simpa [f,g] using H
  exact congrArg Subtype.val H'

end Tuple

#print axioms coordinateAutomorphism_of_two_presentations
#print axioms generatedCoordinateAutomorphism_of_tuple_relation
end Vienna08
