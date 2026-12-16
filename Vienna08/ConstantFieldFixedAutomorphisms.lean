module
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Vienna08.ClosedLiouvillianTower

@[expose] public section

open Polynomial Set
namespace Vienna08
set_option maxHeartbeats 1600000

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed F]

/-- Translate a single transcendental element by one inside an algebraically
closed extension, fixing all coefficients. -/
theorem exists_constAlgEquiv_moves_transcendental {x : F} (hx : Transcendental K x) :
    ∃ e : F ≃ₐ[K] F, e x = x+1 := by
  classical
  have hs : AlgebraicIndepOn K (id : F → F) ({x} : Set F) := by
    change AlgebraicIndependent K ((↑) : ({x} : Set F) → F)
    rw [algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set F))]
    exact hx
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset hs
  let V := Algebra.adjoin K (Set.range ((↑) : s → F))
  letI : IsAlgClosure V F := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → F) hs
  let p : s := ⟨x,hsub (Set.mem_singleton _)⟩
  let f : MvPolynomial s K →ₐ[K] MvPolynomial s K :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i + if i=p then 1 else 0)
  let g : MvPolynomial s K →ₐ[K] MvPolynomial s K :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i - if i=p then 1 else 0)
  have hfg : f.comp g = AlgHom.id K _ := by
    ext i
    by_cases e : i=p <;> simp [f,g,e]
  have hgf : g.comp f = AlgHom.id K _ := by
    ext i
    by_cases e : i=p <;> simp [f,g,e]
  let P : MvPolynomial s K ≃ₐ[K] MvPolynomial s K := AlgEquiv.ofAlgHom f g hfg hgf
  let A : MvPolynomial s K ≃ₐ[K] V := hs.1.aevalEquiv
  let S : V ≃ₐ[K] V := A.symm.trans (P.trans A)
  let e : F ≃+* F := IsAlgClosure.equivOfEquiv F F S.toRingEquiv
  have he (a : V) : e (algebraMap V F a) = algebraMap V F (S a) :=
    IsAlgClosure.equivOfEquiv_algebraMap F F S.toRingEquiv a
  have hek (k : K) : e (algebraMap K F k) = algebraMap K F k := by
    rw [IsScalarTower.algebraMap_apply K V F,he,S.commutes]
  let e' : F ≃ₐ[K] F := { __ := e, commutes' := hek }
  refine ⟨e',?_⟩
  have hX : algebraMap V F (A (MvPolynomial.X p)) = x := by
    change ((hs.1.aevalEquiv (MvPolynomial.X p) : V) : F) = x
    simp [p]
  have hP : P (MvPolynomial.X p) = MvPolynomial.X p+1 := by
    change f (MvPolynomial.X p) = _
    simp [f]
  change e x=x+1
  conv_lhs => rw [← hX,he]
  change algebraMap V F (A (P (A.symm (A (MvPolynomial.X p))))) = x+1
  rw [AlgEquiv.symm_apply_apply,hP,map_add,map_add,map_one,map_one,hX]

/-- Fixed elements of all constant-field automorphisms are constants. -/
theorem fixedBy_all_algebraEquiv_is_constant [IsAlgClosed K] {x : F}
    (h : ∀ e : F ≃ₐ[K] F, e x = x) : ∃ a : K, algebraMap K F a = x := by
  apply isAlgebraic_into_algClosed_base_eq_algebraMap
  by_contra ht
  obtain ⟨e,he⟩ := exists_constAlgEquiv_moves_transcendental (F:=F) ht
  have hh : x=x+1 := (h e).symm.trans he
  exact one_ne_zero (add_left_cancel (show x+1=x+0 by simpa using hh.symm))

end Vienna08
