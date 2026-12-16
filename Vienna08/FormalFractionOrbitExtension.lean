module
public import Vienna08.FormalRationalOrbitArc

@[expose] public section
open scoped PowerSeries nonZeroDivisors
namespace Vienna08

variable {A L E : Type*} [CommRing A] [IsDomain A] [Field L] [Field E]
  [Algebra A L] [IsFractionRing A L]

/-- Localization of a centered homomorphism without introducing a pole,
and simultaneous control of the center and the restriction. -/
theorem formalArc_extend_fraction (f : A →+* E⟦X⟧) (j : L →+* E)
    (hf : PowerSeries.constantCoeff.comp f = j.comp (algebraMap A L)) :
    ∃ e : L →+* E⟦X⟧, e.comp (algebraMap A L) = f ∧ PowerSeries.constantCoeff.comp e = j := by
  have hu (p : A⁰) : IsUnit (f p) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    change (PowerSeries.constantCoeff.comp f) (p:A) ≠ 0
    rw [hf,RingHom.comp_apply]
    simpa only [map_zero] using j.injective.ne ((IsFractionRing.injective A L).ne (nonZeroDivisors.ne_zero p.property))
  let e : L →+* E⟦X⟧ := IsLocalization.lift hu
  have he : e.comp (algebraMap A L) = f := IsLocalization.lift_comp hu
  refine ⟨e,he,?_⟩
  apply IsFractionRing.ringHom_ext (A:=A)
  intro p
  change PowerSeries.constantCoeff (e (algebraMap A L p)) = j (algebraMap A L p)
  have hep : e (algebraMap A L p) = f p := RingHom.congr_fun he p
  rw [hep]
  exact RingHom.congr_fun hf p

#print axioms formalArc_extend_fraction
end Vienna08
