module

public import Vienna08.InitialSignIntegral
public import Vienna08.TiltedGradientInverse

@[expose] public section

open Set MeasureTheory
open scoped ComplexOrder

namespace Vienna08

theorem tiltedGradientInverse_isMinOn {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (y : Coord) :
    IsMinOn (tiltedObjective ρ t y) (strictDomain pauliBasis)
      (tiltedGradientInverse hρ ht y).val := by
  obtain ⟨q, hq, hm⟩ := exists_min_tiltedObjective hρ ht y
  have hgrad : tiltedGradient ρ t q = y := by
    funext i
    exact (tiltedObjective_stationary hq hm (Pi.single i 1)).trans (dot_single_one y i)
  have hqeq : tiltedGradientInverse hρ ht y = ⟨q, hq⟩ := by
    rw [← hgrad]
    exact tiltedGradientInverse_apply_gradient hρ ht ⟨q, hq⟩
  rwa [hqeq]

theorem signCoordinates_involutive (negate : Fin 15 → Bool) :
    Function.Involutive (signCoordinates negate) := by
  intro q
  funext i
  cases h : negate i <;> simp [signCoordinates_apply, h]

theorem dot_signCoordinates (negate : Fin 15 → Bool) (x y : Coord) :
    dot (signCoordinates negate x) (signCoordinates negate y) = dot x y := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  cases h : negate i <;> simp [signCoordinates_apply, h]

theorem initialMinimizer_covariant_of_invariant
    {ρ : Operator} (hρ : ρ.PosSemidef) (negate : Fin 15 → Bool)
    (hdom : ∀ q, q ∈ strictDomain pauliBasis →
      signCoordinates negate q ∈ strictDomain pauliBasis)
    (hobj : ∀ y q, q ∈ strictDomain pauliBasis →
       tiltedObjective ρ 0 (signCoordinates negate y) (signCoordinates negate q) =
         tiltedObjective ρ 0 y q)
    (y : Coord) :
    (tiltedGradientInverse hρ (le_refl 0) (signCoordinates negate y)).val =
      signCoordinates negate (tiltedGradientInverse hρ (le_refl 0) y).val := by
  let q := tiltedGradientInverse hρ (le_refl 0) y
  let q' := tiltedGradientInverse hρ (le_refl 0) (signCoordinates negate y)
  have h' : IsMinOn (tiltedObjective ρ 0 (signCoordinates negate y)) (strictDomain pauliBasis)
      (signCoordinates negate q.val) := by
    intro r hr
    have hle := tiltedGradientInverse_isMinOn hρ (le_refl 0) y (hdom r hr)
    change tiltedObjective ρ 0 y q.val ≤
      tiltedObjective ρ 0 y (signCoordinates negate r) at hle
    rw [← hobj y q.val q.property, ← hobj y (signCoordinates negate r) (hdom r hr),
      signCoordinates_involutive negate r] at hle
    exact hle
  obtain ⟨w, _, hu⟩ := exists_unique_tiltedObjective_minimizer hρ (le_refl 0)
    (signCoordinates negate y)
  have hw₁ := hu q'.val ⟨q'.property,
    tiltedGradientInverse_isMinOn hρ (le_refl 0) (signCoordinates negate y)⟩
  have hw₂ := hu (signCoordinates negate q.val) ⟨hdom q.val q.property, h'⟩
  exact hw₁.trans hw₂.symm

theorem initialMinimizer_coord_integral_zero_of_invariant
    {ρ : Operator} (hρ : ρ.PosSemidef) (negate : Fin 15 → Bool)
    (hdom : ∀ q, q ∈ strictDomain pauliBasis →
      signCoordinates negate q ∈ strictDomain pauliBasis)
    (hobj : ∀ y q, q ∈ strictDomain pauliBasis →
       tiltedObjective ρ 0 (signCoordinates negate y) (signCoordinates negate q) =
         tiltedObjective ρ 0 y q)
    (k : Fin 15) (hflip : negate k = true) :
    (∫ y in initialTiltBall, (tiltedGradientInverse hρ (le_refl 0) y).val k) = 0 := by
  apply initialTiltBall_coord_integral_zero_of_odd negate
  intro y _
  rw [initialMinimizer_covariant_of_invariant hρ negate hdom hobj y,
    signCoordinates_apply, if_pos hflip]

end Vienna08
