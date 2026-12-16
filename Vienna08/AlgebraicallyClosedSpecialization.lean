module
public import Vienna08.ReducedCoordinateNullstellensatz
public import Vienna08.GeneratedFormalOrbitArc

@[expose] public section
namespace Vienna08

/-- A reduced finite-type algebra over an algebraically closed field
has a scalar specialization avoiding a prescribed nonzero element. -/
theorem algClosed_specialization_avoids
    {K A J : Type*} [Field K] [IsAlgClosed K] [CommRing A] [IsReduced A] [Algebra K A]
    [Finite J] (v : J → A) (hs : Function.Surjective (MvPolynomial.aeval (R:=K) v))
    (a : A) (ha : a≠0) :
    ∃ f : A →ₐ[K] K, f a≠0 := by
  classical
  obtain ⟨p,hp⟩ := hs a
  by_contra h
  push_neg at h
  have hp₀ : MvPolynomial.aeval v p=0 := by
    apply reducedPolynomialRelations_pointwise v p
    intro z hz
    obtain ⟨g,hg⟩ := ringHom_descend_of_surjective (MvPolynomial.aeval v).toRingHom
      (MvPolynomial.aeval (R:=K) z).toRingHom hs hz
    have hg₀ (q : MvPolynomial J K) : g (MvPolynomial.aeval v q) = MvPolynomial.aeval z q :=
      RingHom.congr_fun hg q
    let f : A →ₐ[K] K :=
      { __ := g
        commutes' := fun c => by
          have h := hg₀ (MvPolynomial.C c)
          change g (algebraMap K A c) = algebraMap K K c
          simpa only [MvPolynomial.aeval_C,Algebra.algebraMap_self,RingHom.id_apply] using h }
    rw [← hg₀,hp]
    exact h f
  exact ha (hp.symm.trans hp₀)

#print axioms algClosed_specialization_avoids
end Vienna08
