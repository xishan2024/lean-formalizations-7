module
public import Vienna08.RepeatedCoverLiouvillianStep

@[expose] public section

open Differential

namespace Vienna08

variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]

def DerivationStable (D : Derivation ℤ E E) (G : IntermediateField K E) : Prop :=
  ∀ x ∈ G, D x ∈ G

noncomputable def restrictFieldDerivation (D : Derivation ℤ E E) (G : IntermediateField K E)
    (hG : DerivationStable D G) : Derivation ℤ G G := by
  let f : G →+ G :=
    { toFun x := ⟨D x,hG x x.2⟩
      map_zero' := Subtype.ext D.map_zero
      map_add' x y := Subtype.ext (D.map_add x y) }
  refine Derivation.mk' (D := f.toIntLinearMap) ?_
  intro x y
  apply Subtype.ext
  change D ((x:E)*(y:E)) = (x:E)*D y+(y:E)*D x
  simpa only [smul_eq_mul] using D.leibniz (x:E) (y:E)

theorem restrictFieldDerivation_apply (D : Derivation ℤ E E) (G : IntermediateField K E)
    (hG : DerivationStable D G) (x : G) :
    ((restrictFieldDerivation D G hG x : G) : E) = D x := rfl

def ClosedLiouvillianStep (D : Derivation ℤ E E) (F G : IntermediateField K E)
    (hFG : F ≤ G) (hG : DerivationStable D G) : Prop :=
  letI : Algebra F G := (IntermediateField.inclusion hFG).toAlgebra
  ∃ t : G, Transcendental F t ∧
    (∀ w : G, IsAlgebraic (Algebra.adjoin F ({t} : Set G)) w) ∧
    ((∃ a : F, restrictFieldDerivation D G hG t = algebraMap F G a) ∨
      (∃ a : F, restrictFieldDerivation D G hG t = algebraMap F G a*t))

/-- Algebraic closures are made explicit at each stage. Adjunction of
algebraic elements alone introduces nothing at an algebraically closed
stage, so every nontrivial edge is primitive or exponential. -/
inductive ClosedLiouvillianReach (D : Derivation ℤ E E) (F₀ : IntermediateField K E) :
    IntermediateField K E → Prop
  | base (hstable : DerivationStable D F₀) (hclosed : IsAlgClosed F₀) :
      ClosedLiouvillianReach D F₀ F₀
  | step {F G : IntermediateField K E} (prev : ClosedLiouvillianReach D F₀ F)
      (hFG : F ≤ G) (stable : DerivationStable D G) (closed : IsAlgClosed G)
      (edge : ClosedLiouvillianStep D F G hFG stable) :
      ClosedLiouvillianReach D F₀ G

theorem ClosedLiouvillianReach.stable {D : Derivation ℤ E E} {F G : IntermediateField K E}
    (h : ClosedLiouvillianReach D F G) : DerivationStable D G := by
  cases h with
  | base h _ => exact h
  | step _ _ h _ _ => exact h

theorem ClosedLiouvillianReach.closed {D : Derivation ℤ E E} {F G : IntermediateField K E}
    (h : ClosedLiouvillianReach D F G) : IsAlgClosed G := by
  cases h with
  | base _ h => exact h
  | step _ _ _ h _ => exact h

theorem ClosedLiouvillianReach.le {D : Derivation ℤ E E} {F G : IntermediateField K E}
    (h : ClosedLiouvillianReach D F G) : F ≤ G := by
  induction h with
  | base _ _ => exact le_rfl
  | step _ h _ _ _ ih => exact ih.trans h

theorem mem_intermediate_of_isAlgebraic (G : IntermediateField K E) [IsAlgClosed G]
    {x : E} (hx : IsAlgebraic G x) : x ∈ G := by
  let L := IntermediateField.adjoin G ({x} : Set E)
  letI : Algebra.IsAlgebraic G L := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have hL : L = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L
  have hM : x ∈ (⊥ : IntermediateField G E) := by
    rw [← hL]
    exact IntermediateField.subset_adjoin G _ (Set.mem_singleton _)
  obtain ⟨a,ha⟩ := hM
  rw [← ha]
  exact a.2

theorem mem_intermediate_of_square (G : IntermediateField K E) [IsAlgClosed G]
    {x : E} (hx : x^2 ∈ G) : x ∈ G := by
  apply mem_intermediate_of_isAlgebraic G
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  exact isAlgebraic_algebraMap (⟨x^2,hx⟩ : G)

theorem isAlgebraic_into_algClosed_base_eq_algebraMap {F G : Type*}
    [Field F] [Field G] [Algebra F G] [IsAlgClosed F] {a : G}
    (ha : IsAlgebraic F a) : ∃ y : F, algebraMap F G y = a := by
  let L := IntermediateField.adjoin F ({a} : Set G)
  letI : Algebra.IsAlgebraic F L := IntermediateField.isAlgebraic_adjoin_simple ha.isIntegral
  have hL : L = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L
  have hm : a ∈ (⊥ : IntermediateField F G) := by
    rw [← hL]
    exact IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  exact hm

/-- The first-occurrence argument for a finite primitive/exponential
tower, applied to the coordinates of the actual repeated-spectrum curve. -/
theorem closed_liouvillian_tower_excludes_cover_coords [CharZero E]
    (D : Derivation ℤ E E) {F₀ G : IntermediateField K E}
    (hTower : ClosedLiouvillianReach D F₀ G)
    {u x s r : E} (hu : Transcendental K u) (hu₀ : u ∈ F₀)
    (hx : 1+x ≠ 0)
    (hcon : (5/4)*s^2-u*(1+x)*s+(3/4)*x^2+(1/2)*x-1/4=0)
    (hsq : r^2=x^2+s^2)
    (hlog : D (repeatedRelativeZ u x s r) = D (repeatedRelativeY r)/repeatedRelativeY r)
    (hconst : ∀ c : E, D c = 0 → ∃ a : K, algebraMap K E a = c)
    (hBase : ¬ (x ∈ F₀ ∧ s ∈ F₀)) :
    ¬ (x ∈ G ∧ s ∈ G) := by
  induction hTower with
  | base _ _ => exact hBase
  | @step F G prev hFG hStable hClosed hStep ih =>
    intro hBoth
    letI : IsAlgClosed F := prev.closed
    letI : IsAlgClosed G := hClosed
    letI : Algebra F G := (IntermediateField.inclusion hFG).toAlgebra
    let DG := restrictFieldDerivation D G hStable
    let UF : F := ⟨u,prev.le hu₀⟩
    let j := G.val
    let X : G := ⟨x,hBoth.1⟩
    let S : G := ⟨s,hBoth.2⟩
    have hR : r ∈ G := by
      apply mem_intermediate_of_square G
      rw [hsq]
      rw [pow_two,pow_two]
      exact G.add_mem (G.mul_mem hBoth.1 hBoth.1) (G.mul_mem hBoth.2 hBoth.2)
    let R : G := ⟨r,hR⟩
    have hUF : Transcendental K UF := fun hA => hu (hA.algHom F.val)
    have hX : 1+X ≠ 0 := by
      intro he
      have hh := congrArg Subtype.val he
      exact hx hh
    have hhcon : (5/4)*S^2-(algebraMap F G UF)*(1+X)*S+
        (3/4)*X^2+(1/2)*X-1/4=0 := by
      apply j.injective
      simp only [map_sub,map_add,map_mul,map_pow,map_div₀,map_one,map_ofNat,map_zero]
      exact hcon
    have hsqG : R^2=X^2+S^2 := by
      apply j.injective
      simp only [map_add,map_pow]
      exact hsq
    have hnt : ¬ (IsAlgebraic F X ∧ IsAlgebraic F S) := by
      rintro ⟨hxA,hsA⟩
      obtain ⟨a,ha⟩ := isAlgebraic_into_algClosed_base_eq_algebraMap hxA
      obtain ⟨b,hb⟩ := isAlgebraic_into_algClosed_base_eq_algebraMap hsA
      apply ih
      have hax : (a : E) = x := congrArg Subtype.val ha
      have hbs : (b : E) = s := congrArg Subtype.val hb
      exact ⟨hax ▸ a.2,hbs ▸ b.2⟩
    have hDC (c : F) : ∃ d : F, DG (algebraMap F G c) = algebraMap F G d := by
      refine ⟨⟨D c,prev.stable c c.2⟩,Subtype.ext ?_⟩
      rfl
    have hconstG (c : G) (hc : DG c = 0) : ∃ c₀ : F, algebraMap F G c₀ = c := by
      obtain ⟨a,ha⟩ := hconst c (congrArg Subtype.val hc)
      exact ⟨algebraMap K F a,Subtype.ext ha⟩
    have hlogG : DG (repeatedRelativeZ (algebraMap F G UF) X S R) =
        DG (repeatedRelativeY R)/repeatedRelativeY R := by
      apply j.injective
      rw [map_div₀]
      change D (j (repeatedRelativeZ (algebraMap F G UF) X S R)) =
        D (j (repeatedRelativeY R))/j (repeatedRelativeY R)
      simp only [repeatedRelativeZ,repeatedRelativeY,map_div₀,map_mul,map_sub,map_add,map_one,map_ofNat]
      exact hlog
    obtain ⟨t,ht,hA,hDt⟩ := hStep
    exact repeatedCover_no_Liouvillian_step hUF DG ht hX hhcon hsqG hnt hA hDC hDt hconstG hlogG

end Vienna08
