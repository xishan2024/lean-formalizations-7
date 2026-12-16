module
public import Vienna08.ClosedLiouvillianTower
public import Vienna08.SimpleActualPoleCoordinates

@[expose] public section

open Differential
open scoped RatFunc

namespace Vienna08

variable {K E : Type*} [Field K] [CharZero K] [Field E] [CharZero E] [Algebra K E]

theorem simpleCover_tower_excludes_chart
    (D : Derivation ℤ E E) {F₀ G : IntermediateField K E}
    (hTower : ClosedLiouvillianReach D F₀ G)
    {u t b r : E} (hu : Transcendental K u) (hu₀ : u ∈ F₀)
    (hb : (5/4)*b^2-u*b+simpleHypConstant t=0)
    (hr : r^2=(simpleHypW t^2+b^2)/(1-simpleHypZ t)^2)
    (hlog : D (simpleCurveLog u (simpleHypZ t) (simpleHypW t) b r) =
      D (simpleCurveLogArg r)/simpleCurveLogArg r)
    (hconst : ∀ c : E, D c = 0 → ∃ a : K, algebraMap K E a = c)
    (hBase : t ∉ F₀) : t ∉ G := by
  induction hTower with
  | base _ _ => exact hBase
  | @step F G prev hFG hStable hClosed hStep ih =>
    intro hT
    letI : IsAlgClosed F := prev.closed
    letI : IsAlgClosed G := hClosed
    letI : Algebra F G := (IntermediateField.inclusion hFG).toAlgebra
    let DG := restrictFieldDerivation D G hStable
    let UF : F := ⟨u,prev.le hu₀⟩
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
    have hU : u ∈ G := hFG (prev.le hu₀)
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
    have hUF : Transcendental K UF := fun h => hu (h.algHom F.val)
    have hTF : Transcendental F T := by
      intro h
      obtain ⟨a,ha⟩ := isAlgebraic_into_algClosed_base_eq_algebraMap h
      apply ih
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
      ⟨⟨D c,prev.stable c c.2⟩,Subtype.ext rfl⟩
    have hconstG (c : G) (hc : DG c = 0) : ∃ c₀ : F, algebraMap F G c₀ = c := by
      obtain ⟨a,ha⟩ := hconst c (congrArg Subtype.val hc)
      exact ⟨algebraMap K F a,Subtype.ext ha⟩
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
    obtain ⟨v,hv,hExt,hDv⟩ := hStep
    exact logarithmic_pair_no_primitive_or_exponential_step DG hv hy hz hExt hDC hDv hconstG hlogG

end Vienna08
