module
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Nilpotent.Lemmas

@[expose] public section
namespace Vienna08

/-- With reduced target, the actual polynomial relations are exactly the
equations holding on all points of the zero locus over the algebraically
closed coefficient field. -/
theorem reducedPolynomialRelations_pointwise {K B J : Type*}
    [Field K] [IsAlgClosed K] [CommRing B] [IsReduced B] [Algebra K B] [Finite J]
    (v : J → B) (q : MvPolynomial J K)
    (h : ∀ x : J → K, (∀ p : MvPolynomial J K, MvPolynomial.aeval v p=0 →
      MvPolynomial.aeval x p=0) → MvPolynomial.aeval x q=0) :
    MvPolynomial.aeval v q=0 := by
  let f := (MvPolynomial.aeval (R:=K) v).toRingHom
  let J₀ := RingHom.ker f
  have hv : q ∈ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K J₀) := by
    intro x hx
    exact h x (fun p hp => hx p hp)
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hv
  obtain ⟨n,hn⟩ := hv
  have he : f (q^n) = 0 := hn
  rw [map_pow] at he
  exact (show IsNilpotent (f q) from ⟨n,he⟩).eq_zero

#print axioms reducedPolynomialRelations_pointwise
end Vienna08
