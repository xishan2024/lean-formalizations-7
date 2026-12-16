module
public import Vienna08.LowRankBellTriangularIFT

@[expose] public section
namespace Vienna08
set_option maxHeartbeats 1350000

variable {A B C X Y Z : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem lowRank_threeBlockJacobian_invertible
    (D : (A × (B × C)) →L[ℝ] (X × (Y × Z)))
    {a : A →L[ℝ] X} {b : B →L[ℝ] Y} {c : C →L[ℝ] Z}
    (ha : a.IsInvertible) (hb : b.IsInvertible) (hc : c.IsInvertible)
    (h1 : ∀ u v w, (D (u,v,w)).1 = a u)
    (h2 : ∀ v w, (D (0,v,w)).2.1 = b v)
    (h3 : ∀ w, (D (0,0,w)).2.2 = c w) : D.IsInvertible := by
  let D0 := (ContinuousLinearMap.snd ℝ X (Y × Z)).comp
    (D.comp (ContinuousLinearMap.inr ℝ A (B × C)))
  let C0 := (ContinuousLinearMap.snd ℝ Y Z).comp (D0.comp (ContinuousLinearMap.inl ℝ B C))
  let B0 := (ContinuousLinearMap.snd ℝ X (Y × Z)).comp
    (D.comp (ContinuousLinearMap.inl ℝ A (B × C)))
  have hD0 : D0 = (b.comp (ContinuousLinearMap.fst ℝ B C)).prod
      (C0.comp (ContinuousLinearMap.fst ℝ B C) + c.comp (ContinuousLinearMap.snd ℝ B C)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨v,w⟩
    apply Prod.ext
    · exact h2 v w
    · change (D0 (v,w)).2 = (D0 (v,0)).2 + c w
      have he : ((v,w) : B × C) = (v,0)+(0,w) := by simp
      have hh := congrArg (fun p : Y × Z => p.2) (congrArg D0 he)
      rw [map_add,Prod.snd_add] at hh
      exact hh.trans (congrArg ((D0 (v,0)).2 + ·) (h3 w))
  have hI : D0.IsInvertible := by rw [hD0]; exact lowRank_triangularCLM_invertible hb C0 hc
  have hD : D = (a.comp (ContinuousLinearMap.fst ℝ A (B × C))).prod
      (B0.comp (ContinuousLinearMap.fst ℝ A (B × C)) +
        D0.comp (ContinuousLinearMap.snd ℝ A (B × C))) := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v,w⟩
    apply Prod.ext
    · exact h1 u v w
    · change (D (u,v,w)).2 = (D (u,0,0)).2+(D (0,v,w)).2
      have he : ((u,v,w) : A × (B × C)) = (u,0,0)+(0,v,w) := by simp
      have hh := congrArg (fun p : X × (Y × Z) => p.2) (congrArg D he)
      rwa [map_add,Prod.snd_add] at hh
  rw [hD]
  exact lowRank_triangularCLM_invertible ha B0 hI

#print axioms lowRank_threeBlockJacobian_invertible
end Vienna08
