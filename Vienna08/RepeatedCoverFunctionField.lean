module
public import Vienna08.RepeatedDoubleCover
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

open Polynomial
open scoped RatFunc

namespace Vienna08

variable {F : Type*} [Field F] [CharZero F]

theorem repeatedConic_chart_coordinates {u x s : F} (hx : 1+x ≠ 0)
    (h : (5/4)*s^2-u*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 = 0) :
    let t := s/(1+x)
    let d := repeatedCoverD u t
    d ≠ 0 ∧ x = 1/d-1 ∧ s = t/d := by
  let t := s/(1+x)
  let d := repeatedCoverD u t
  have hs : t*(1+x) = s := div_mul_cancel₀ _ hx
  have hh := repeatedConic_tangent_param_identity u t x
  rw [hs,h] at hh
  have he : d*(1+x) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hx)
  have hd : d ≠ 0 := by intro he'; simp [he'] at he
  have hx' : 1/d = 1+x := (div_eq_iff hd).mpr (he.symm.trans (mul_comm _ _))
  have hs' : s = t/d := (eq_div_iff hd).mpr (by
    calc
      s*d = t*(d*(1+x)) := by rw [← hs]; ring
      _ = t := by rw [he,mul_one])
  exact ⟨hd,by rw [hx']; ring,hs'⟩

noncomputable def repeatedCoverPolynomial (u : F) : (RatFunc F)[X] :=
  let d := repeatedCoverD (algebraMap F (RatFunc F) u) RatFunc.X
  Polynomial.X^2 - Polynomial.C ((1/d-1)^2+(RatFunc.X/d)^2)

abbrev RepeatedCoverFunctionField (u : F) := AdjoinRoot (repeatedCoverPolynomial u)

theorem repeatedCoverPolynomial_irreducible [IsAlgClosed F] {K : Type*} [Field K]
    [Algebra K F] {u : F} (hu : Transcendental K u) :
    Irreducible (repeatedCoverPolynomial u) := repeatedCover_quadratic_irreducible hu


/-- Evaluation at a chart coordinate and a compatible root. -/
noncomputable def repeatedCover_eval {E : Type*} [Field E] [Algebra F E]
    (u : F) {t : E} (ht : Transcendental F t) (r : E)
    (hr : let d := repeatedCoverD (algebraMap F E u) t
      r^2 = (1/d-1)^2+(t/d)^2) :
    RepeatedCoverFunctionField u →ₐ[F] E := by
  let e := evalTranscendentalRatFunc t ht
  refine AdjoinRoot.liftAlgHom (repeatedCoverPolynomial u) e r ?_
  have hX : e RatFunc.X = t := evalTranscendentalRatFunc_X _ _
  have hu : e (algebraMap F (RatFunc F) u) = algebraMap F E u := e.commutes u
  have hd : e (repeatedCoverD (algebraMap F (RatFunc F) u) RatFunc.X) =
      repeatedCoverD (algebraMap F E u) t := by
    unfold repeatedCoverD
    simp only [map_sub,map_add,map_div₀,map_mul,map_pow,map_ofNat,hX,hu]
  dsimp only [repeatedCoverPolynomial]
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  change r^2 - e ((1/(repeatedCoverD _ _) - 1)^2 + (RatFunc.X / repeatedCoverD _ _)^2) = 0
  simp only [map_add,map_pow,map_sub,map_div₀,map_one,hd,hX]
  exact sub_eq_zero.mpr hr

theorem repeatedCover_eval_root {E : Type*} [Field E] [Algebra F E]
    (u : F) {t : E} (ht : Transcendental F t) (r : E)
    (hr : let d := repeatedCoverD (algebraMap F E u) t
      r^2 = (1/d-1)^2+(t/d)^2) :
    repeatedCover_eval u ht r hr (AdjoinRoot.root (repeatedCoverPolynomial u)) = r := by
  simp [repeatedCover_eval]

theorem repeatedCover_eval_base {E : Type*} [Field E] [Algebra F E]
    (u : F) {t : E} (ht : Transcendental F t) (r : E)
    (hr : let d := repeatedCoverD (algebraMap F E u) t
      r^2 = (1/d-1)^2+(t/d)^2) (f : RatFunc F) :
    repeatedCover_eval u ht r hr (AdjoinRoot.of (repeatedCoverPolynomial u) f) =
      evalTranscendentalRatFunc t ht f := by
  simp [repeatedCover_eval]


noncomputable def repeatedCoverX (u : F) : RepeatedCoverFunctionField u :=
  AdjoinRoot.of _ (1/repeatedCoverD (algebraMap F (RatFunc F) u) RatFunc.X-1)

noncomputable def repeatedCoverS (u : F) : RepeatedCoverFunctionField u :=
  AdjoinRoot.of _ (RatFunc.X/repeatedCoverD (algebraMap F (RatFunc F) u) RatFunc.X)

noncomputable def repeatedCoverR (u : F) : RepeatedCoverFunctionField u :=
  AdjoinRoot.root _

noncomputable def repeatedCoverY (u : F) [Fact (Irreducible (repeatedCoverPolynomial u))] :
    RepeatedCoverFunctionField u :=
  (1+repeatedCoverR u)/(1-repeatedCoverR u)

noncomputable def repeatedCoverZ (u : F) [Fact (Irreducible (repeatedCoverPolynomial u))] :
    RepeatedCoverFunctionField u :=
  let x := repeatedCoverX u
  let s := repeatedCoverS u
  let r := repeatedCoverR u
  let j := AdjoinRoot.of (repeatedCoverPolynomial u)
  let p := j (algebraMap F (RatFunc F) (1/4))
  let v := j (algebraMap F (RatFunc F) (1/2))
  let t := j (algebraMap F (RatFunc F) u)
  j (algebraMap F (RatFunc F) 2) * r * (s*(x-p)/((v*s-t*x)*x*(1+x)))

theorem repeatedCover_eval_XS {E : Type*} [Field E] [Algebra F E]
    (u : F) {t : E} (ht : Transcendental F t) (r : E)
    (hr : let d := repeatedCoverD (algebraMap F E u) t
      r^2 = (1/d-1)^2+(t/d)^2) :
    let d := repeatedCoverD (algebraMap F E u) t
    repeatedCover_eval u ht r hr (repeatedCoverX u) = 1/d-1 ∧
      repeatedCover_eval u ht r hr (repeatedCoverS u) = t/d := by
  have hX := evalTranscendentalRatFunc_X t ht
  have hD : evalTranscendentalRatFunc t ht (repeatedCoverD
      (algebraMap F (RatFunc F) u) RatFunc.X) = repeatedCoverD (algebraMap F E u) t := by
    unfold repeatedCoverD
    simp only [map_sub,map_add,map_div₀,map_mul,map_pow,map_ofNat,hX,AlgHom.commutes]
  constructor
  · rw [repeatedCoverX,repeatedCover_eval_base,map_sub,map_div₀,map_one,hD]
  · rw [repeatedCoverS,repeatedCover_eval_base,map_div₀,hD,hX]

end Vienna08
