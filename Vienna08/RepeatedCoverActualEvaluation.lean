module
public import Vienna08.RepeatedCoverPoleEvaluation

@[expose] public section

open scoped RatFunc

namespace Vienna08

variable {F E : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field E] [Algebra F E]
variable {K : Type*} [Field K] [CharZero K] [Algebra K F]

noncomputable def repeatedRelativeY (r : E) := (1+r)/(1-r)

noncomputable def repeatedRelativeZ (u x s r : E) :=
  2*r*(s*(x-1/4) / (((1/2)*s-u*x)*x*(1+x)))

theorem repeatedCover_eval_chart_transcendental {u : F} {x s : E}
    (hx : 1+x ≠ 0)
    (h : (5/4)*s^2-(algebraMap F E u)*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 = 0)
    (hnt : ¬ (IsAlgebraic F x ∧ IsAlgebraic F s)) :
    Transcendental F (s/(1+x)) := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨hd,hx',hs'⟩ := repeatedConic_chart_coordinates hx h
  intro ht
  apply hnt
  let j := algebraMap F E
  let t := s/(1+x)
  have hc (c : F) : IsAlgebraic F (j c) := isAlgebraic_algebraMap c
  have ha : IsAlgebraic F (repeatedCoverD (j u) t) := by
    unfold repeatedCoverD
    have he (a b : F) : j (a/b) = j a/j b := map_div₀ _ _ _
    rw [← show j (3/4) = 3/4 by rw [he]; simp only [j,map_ofNat],
      ← show j (5/4) = 5/4 by rw [he]; simp only [j,map_ofNat]]
    exact ((hc (3/4)).add ((hc (5/4)).mul (ht.pow 2))).sub ((hc u).mul ht)
  constructor
  · rw [hx',one_div]; exact ha.inv.sub isAlgebraic_one
  · rw [hs',div_eq_mul_inv]; exact ht.mul ha.inv

theorem repeatedCover_eval_YZ {u : F} [Fact (Irreducible (repeatedCoverPolynomial u))]
    {x s r : E} (hx : 1+x ≠ 0)
    (h : (5/4)*s^2-(algebraMap F E u)*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 = 0)
    (hr : r^2 = x^2+s^2) (hnt : ¬ (IsAlgebraic F x ∧ IsAlgebraic F s)) :
    ∃ e : RepeatedCoverFunctionField u →ₐ[F] E,
      e (repeatedCoverY u) = repeatedRelativeY r ∧
      e (repeatedCoverZ u) = repeatedRelativeZ (algebraMap F E u) x s r := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let t := s/(1+x)
  let d := repeatedCoverD (algebraMap F E u) t
  obtain ⟨hd,hx',hs'⟩ := repeatedConic_chart_coordinates hx h
  have ht := repeatedCover_eval_chart_transcendental hx h hnt
  have hR : r^2 = (1/d-1)^2+(t/d)^2 := by rw [← hx',← hs']; exact hr
  let e := repeatedCover_eval u ht r hR
  have hxs := repeatedCover_eval_XS u ht r hR
  refine ⟨e,?_,?_⟩
  · dsimp only [e,repeatedCoverY,repeatedCoverR,repeatedRelativeY]
    simp only [map_div₀,map_add,map_sub,map_one,repeatedCover_eval_root]
  · dsimp only [e,repeatedCoverZ,repeatedCoverR,repeatedRelativeZ]
    simp only [map_mul,map_div₀,map_add,map_sub,map_one,repeatedCover_eval_root,
      repeatedCover_eval_base,AlgHom.commutes,hxs.1,hxs.2,← hx',← hs',map_ofNat]

theorem actual_cover_pair_transcendental {u : F} (hu : Transcendental K u)
    {x s r : E} (hx : 1+x ≠ 0)
    (h : (5/4)*s^2-(algebraMap F E u)*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4 = 0)
    (hr : r^2 = x^2+s^2) (hnt : ¬ (IsAlgebraic F x ∧ IsAlgebraic F s)) :
    Transcendental F (repeatedRelativeY r) ∧
      Transcendental F (repeatedRelativeZ (algebraMap F E u) x s r) := by
  letI : Fact (Irreducible (repeatedCoverPolynomial u)) := ⟨repeatedCoverPolynomial_irreducible hu⟩
  obtain ⟨e,hy,hz⟩ := repeatedCover_eval_YZ hx h hr hnt
  obtain ⟨hY,hZ⟩ := repeatedCover_coordinates_transcendental (F := F) hu
  constructor
  · rw [← hy]; intro hA
    exact hY ((isAlgebraic_algHom_iff e e.injective).mp hA)
  · rw [← hz]; intro hA
    exact hZ ((isAlgebraic_algHom_iff e e.injective).mp hA)

end Vienna08
