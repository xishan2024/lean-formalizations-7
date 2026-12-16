module
public import Vienna08.FixedCurvePolePolynomial
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section
open Polynomial
open scoped LaurentSeries
namespace Vienna08

variable {K H E : Type*} [Field K] [Field H] [Field E] [Algebra K H] [Algebra K E]

/-- Algebraicity over a single generator gives a nonzero polynomial in
the two original variables, without choosing a rational parametrization. -/
theorem nonzero_bivariate_of_algebraic_adjoin {y z : H}
    (hz : IsAlgebraic (Algebra.adjoin K ({y} : Set H)) z) :
    ∃ p : (Polynomial K)[X], p≠0 ∧ p.eval₂ (Polynomial.aeval y).toRingHom z=0 := by
  let C := Algebra.adjoin K ({y} : Set H)
  let f : K[X] →+* H := (Polynomial.aeval y).toRingHom
  obtain ⟨q,hq,hqe⟩ := hz
  let r := q.map C.val.toRingHom
  have hr : r≠0 := fun hh => hq (Polynomial.map_injective _ (fun _ _ h => Subtype.ext h) (hh.trans (Polynomial.map_zero _).symm))
  have hrl : r ∈ Polynomial.lifts f := by
    apply (Polynomial.lifts_iff_coeff_lifts r).mpr
    intro n
    have hc : (q.coeff n : H) ∈ C := (q.coeff n).property
    have hc' : (q.coeff n : H) ∈ (Polynomial.aeval (R:=K) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact hc
    rw [Polynomial.coeff_map]
    exact hc'
  obtain ⟨p,hp⟩ := hrl
  change p.map f = r at hp
  refine ⟨p,?_,?_⟩
  · intro hh
    rw [hh,Polynomial.map_zero] at hp
    exact hr hp.symm
  · have hrz : r.eval₂ (RingHom.id H) z=0 := by
      rw [show r = q.map C.val.toRingHom from rfl,Polynomial.eval₂_map,RingHom.id_comp]
      exact hqe
    rw [← hp,Polynomial.eval₂_map,RingHom.id_comp] at hrz
    exact hrz

/-- Fixed-curve algebraic dependence forces every finite ordinate
of one coordinate above a pole of the other to be algebraic over
the fixed constants. -/
theorem algebraic_adjoin_residue_at_pole {y z : H}
    (hz : IsAlgebraic (Algebra.adjoin K ({y} : Set H)) z)
    (e : H →ₐ[K] E⸨X⸩)
    (hK : (algebraMap K E⸨X⸩) = (algebraMap E E⸨X⸩).comp (algebraMap K E))
    (hy : 0 ≤ (e y).order) (hpole : (e z).order < 0) :
    IsAlgebraic K ((e y).coeff 0) := by
  obtain ⟨p,hp,he⟩ := nonzero_bivariate_of_algebraic_adjoin hz
  have he₀ := congrArg e.toRingHom he
  rw [Polynomial.hom_eval₂,map_zero] at he₀
  have h : e.toRingHom.comp (Polynomial.aeval y).toRingHom =
      Polynomial.eval₂RingHom ((algebraMap E E⸨X⸩).comp (algebraMap K E)) (e y) := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [← hK]
      simpa using e.commutes c
    · simp
  rw [h] at he₀
  exact pole_relation_residue_algebraic (e y) (e z) hy hpole p hp he₀

#print axioms algebraic_adjoin_residue_at_pole
end Vienna08
