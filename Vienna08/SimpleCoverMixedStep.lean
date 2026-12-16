module
public import Vienna08.ClosedMixedEdgeExclusion
public import Vienna08.SimpleCoverPairAlgebraic
public import Vienna08.SimpleCoverLiouvillianStep

@[expose] public section
open Differential
open scoped LaurentSeries RatFunc
namespace Vienna08
set_option maxHeartbeats 2400000

variable {E : Type*} [Field E] [CharZero E] [Algebra ℂ E]

/-- A first occurrence of the actual simple-spectrum optimizer chart
is ruled out in each of the three allowed kinds of stages. -/
theorem simpleCover_mixed_edge_excludes_chart
    (D : Derivation ℤ E E) (F G : IntermediateField ℂ E) [IsAlgClosed F] [IsAlgClosed G]
    (hFG : F≤G) (hFstable : DerivationStable D F) (hStable : DerivationStable D G)
    (hStep : ClosedLiouvillianStep D F G hFG hStable ∨
      ClosedPVEdge D F G ∨ ClosedFixedCurveEdge D F G)
    {u t b r : E} (hu : Transcendental ℂ u) (huF : u ∈ F) (htF : t ∉ F)
    (hb : (5/4)*b^2-u*b+simpleHypConstant t=0)
    (hr : r^2=(simpleHypW t^2+b^2)/(1-simpleHypZ t)^2)
    (hlog : D (simpleCurveLog u (simpleHypZ t) (simpleHypW t) b r) =
      D (simpleCurveLogArg r)/simpleCurveLogArg r)
    (hconst : ∀ c : E, D c = 0 → ∃ a : ℂ, algebraMap ℂ E a = c)
    (hc₀ : ∀ c : ℂ, D (algebraMap ℂ E c)=0) : t ∉ G := by
  intro hT
  letI : Algebra F G := (IntermediateField.inclusion hFG).toAlgebra
  let DG := restrictFieldDerivation D G hStable
  let UF : F := ⟨u,huF⟩
  let j := G.val
  let T : G := ⟨t,hT⟩
  have hA : simpleHypConstant t ∈ G := by
    let Q := simpleHypConstant T
    have h : j Q = simpleHypConstant t := by
      simp only [Q,simpleHypConstant,simpleHypZ,simpleHypW,map_add,map_sub,map_mul,map_pow,
        map_div₀,map_one,map_ofNat,T]; rfl
    exact h ▸ Q.2
  have hW : simpleHypW t ∈ G := by
    let W := simpleHypW T
    have h : j W = simpleHypW t := by
      simp only [W,simpleHypW,map_add,map_sub,map_mul,map_pow,map_div₀,map_one,map_ofNat,T]
      rfl
    exact h ▸ W.2
  have hZ : simpleHypZ t ∈ G := by
    let Z := simpleHypZ T
    have h : j Z = simpleHypZ t := by
      simp only [Z,simpleHypZ,map_add,map_sub,map_mul,map_pow,map_div₀,map_one,map_ofNat,T]
      rfl
    exact h ▸ Z.2
  have hU : u ∈ G := hFG (huF)
  have hB : b ∈ G := by
    have hc : ((5/2)*b-u)^2 = u^2-5*simpleHypConstant t := by linear_combination 5*hb
    have hs : (5/2)*b-u ∈ G := by
      apply mem_intermediate_of_square G
      rw [hc,pow_two]
      exact G.sub_mem (G.mul_mem hU hU) (G.mul_mem (G.natCast_mem _) hA)
    have he : b=(2/5)*(((5/2)*b-u)+u) := by ring
    rw [he]
    exact G.mul_mem (G.div_mem (G.natCast_mem _) (G.natCast_mem _)) (G.add_mem hs hU)
  have hR : r ∈ G := by
    apply mem_intermediate_of_square G
    rw [hr,pow_two,pow_two,pow_two]
    exact G.div_mem (G.add_mem (G.mul_mem hW hW) (G.mul_mem hB hB))
      (G.mul_mem (G.sub_mem G.one_mem hZ) (G.sub_mem G.one_mem hZ))
  let B : G := ⟨b,hB⟩
  let R : G := ⟨r,hR⟩
  have hUF : Transcendental ℂ UF := fun h => hu (h.algHom F.val)
  have hTF : Transcendental F T := by
    intro h
    obtain ⟨a,ha⟩ := isAlgebraic_into_algClosed_base_eq_algebraMap h
    apply htF
    have hEq : (a:E)=t := congrArg Subtype.val ha
    rw [← hEq]
    exact a.2
  have hBG : (5/4)*B^2-algebraMap F G UF*B+simpleHypConstant T=0 := by
    apply j.injective
    simp only [simpleHypConstant,simpleHypZ,simpleHypW,map_add,map_sub,map_mul,map_pow,map_div₀,
      map_one,map_ofNat,map_zero,UF,B,T]
    exact hb
  have hRG : R^2=(simpleHypW T^2+B^2)/(1-simpleHypZ T)^2 := by
    apply j.injective
    simp only [simpleHypZ,simpleHypW,map_add,map_sub,map_mul,map_pow,map_div₀,
      map_one,map_ofNat,B,T,R]
    exact hr
  have hDC (c : F) : ∃ d : F, DG (algebraMap F G c) = algebraMap F G d :=
    ⟨⟨D c,hFstable c c.2⟩,Subtype.ext rfl⟩
  have hconstG (c : G) (hc : DG c = 0) : ∃ c₀ : F, algebraMap F G c₀ = c := by
    obtain ⟨a,ha⟩ := hconst c (congrArg Subtype.val hc)
    exact ⟨algebraMap ℂ F a,Subtype.ext ha⟩
  have hlogG : DG (simpleCurveLog (algebraMap F G UF) (simpleHypZ T) (simpleHypW T) B R) =
      DG (simpleCurveLogArg R)/simpleCurveLogArg R := by
    apply j.injective
    rw [map_div₀]
    change D (j (simpleCurveLog (algebraMap F G UF) (simpleHypZ T) (simpleHypW T) B R)) =
      D (j (simpleCurveLogArg R))/j (simpleCurveLogArg R)
    simp only [simpleCurveLog,simpleCurveLogArg,simpleHypZ,simpleHypW,map_div₀,map_mul,map_sub,
      map_add,map_pow,map_one,map_ofNat,B,T,R,UF]
    exact hlog
  have hRF := simpleChart_r_transcendental_of_chart hUF hBG hRG hTF
  obtain ⟨hy,hz⟩ := simpleActual_coordinates_transcendental hUF hBG hRG hRF
  let Y := simpleCurveLogArg R
  let Z := simpleCurveLog (algebraMap F G UF) (simpleHypZ T) (simpleHypW T) B R
  have hy0 : Y≠0 := by
    intro h
    apply hy
    change IsAlgebraic F Y
    rw [h]
    exact isAlgebraic_zero
  rcases hStep with hp | hp | hp
  · obtain ⟨v,hv,hExt,hDv⟩ := hp
    exact logarithmic_pair_no_primitive_or_exponential_step DG hv hy hz hExt hDC hDv hconstG hlogG
  · obtain ⟨hY,hZ⟩ := simpleActual_pair_algebraic_over_chart hBG hRG
    have hzY : IsAlgebraic (Algebra.adjoin F ({Y} : Set G)) Z :=
      isAlgebraic_transfer_singleton hy hY hZ
    have hyZ : IsAlgebraic (Algebra.adjoin F ({Z} : Set G)) Y :=
      isAlgebraic_transfer_singleton hz hZ hY
    exact hp.excludes_logPair hFG hFstable hStable hconst hc₀
      Y Z hy hz hy0 hzY hyZ hlogG
  · letI : Fact (Irreducible (simpleFirstPolynomial UF)) := ⟨simpleFirstPolynomial_irreducible UF⟩
    letI : Fact (Irreducible (simpleSecondPolynomial UF)) := ⟨simple_secondCover_irreducible hUF⟩
    let S := AdjoinRoot (simpleSecondPolynomial UF)
    letI : Algebra ℂ S := inferInstance
    letI : IsScalarTower ℂ F S := inferInstance
    obtain ⟨j,_,hjY,hjZ⟩ := simpleActual_eval_YZ_of_chart hBG hRG hTF
    obtain ⟨e₁,e₂,hz₁,hz₂,hy₁,hy₂,hRatio⟩ := simplePole_double_evaluations hUF
    have hsy : simpleDoublePoleY UF≠0 := by
      intro h
      apply hy0
      change simpleCurveLogArg R = 0
      rw [← hjY,h,map_zero]
    have hh : DG (j (simpleDoublePoleLog UF)) =
        DG (j (simpleDoublePoleY UF))/j (simpleDoublePoleY UF) := by
      rw [hjY,hjZ]
      exact hlogG
    exact hp.excludes_logPair_at_two_poles hFG hFstable hStable hconst
      j e₁ e₂ (simpleDoublePoleY UF) (simpleDoublePoleLog UF) hsy
      (by rw [hy₁]) (by rw [hy₂]) (by rw [hz₁]; decide) (by rw [hz₂]; decide) hRatio hh

#print axioms simpleCover_mixed_edge_excludes_chart
end Vienna08
