module

public import Vienna08.FixedIntegral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set

namespace Vienna08

def signLine (negate : Bool) : ℝ ≃ᵐ ℝ where
  toFun x := if negate = true then -x else x
  invFun x := if negate = true then -x else x
  left_inv x := by cases negate <;> simp
  right_inv x := by cases negate <;> simp
  measurable_toFun := by
    cases negate
    · exact measurable_id
    · exact measurable_neg
  measurable_invFun := by
    cases negate
    · exact measurable_id
    · exact measurable_neg

def signCoordinates (negate : Fin 15 → Bool) : Coord ≃ᵐ Coord :=
  MeasurableEquiv.piCongrRight fun i => signLine (negate i)

theorem signCoordinates_apply (negate : Fin 15 → Bool) (q : Coord) (i : Fin 15) :
    signCoordinates negate q i = if negate i = true then -q i else q i := rfl

theorem signLine_measurePreserving (negate : Bool) :
    MeasurePreserving (signLine negate) := by
  cases negate
  · change MeasurePreserving (id : ℝ → ℝ)
    exact ⟨measurable_id, by simp⟩
  · change MeasurePreserving (fun x : ℝ => -x)
    refine ⟨measurable_neg, ?_⟩
    simpa using Real.map_volume_mul_left (a := -1) (by norm_num)

theorem signCoordinates_measurePreserving (negate : Fin 15 → Bool) :
    MeasurePreserving (signCoordinates negate) := by
  exact volume_preserving_pi fun i => signLine_measurePreserving (negate i)

theorem dot_signCoordinates_self (negate : Fin 15 → Bool) (q : Coord) :
    dot (signCoordinates negate q) (signCoordinates negate q) = dot q q := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  cases h : negate i <;> simp [signCoordinates_apply, h]

def initialTiltBall : Set Coord := {y | dot y y ≤ 1}

theorem signCoordinates_preimage_initialTiltBall (negate : Fin 15 → Bool) :
    signCoordinates negate ⁻¹' initialTiltBall = initialTiltBall := by
  ext y
  change dot (signCoordinates negate y) (signCoordinates negate y) ≤ 1 ↔ dot y y ≤ 1
  rw [dot_signCoordinates_self]

theorem initialTiltBall_measurable : MeasurableSet initialTiltBall := by
  have h : Continuous (fun y : Coord => dot y y) := by
    unfold dot
    exact continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_apply i)
  exact (isClosed_le h continuous_const).measurableSet

theorem initialTiltBall_coord_integral_zero_of_odd
    (negate : Fin 15 → Bool) (f : Coord → ℝ)
    (ho : ∀ y ∈ initialTiltBall, f (signCoordinates negate y) = -f y) :
    (∫ y in initialTiltBall, f y) = 0 := by
  have h := (signCoordinates_measurePreserving negate).setIntegral_preimage_emb
    (signCoordinates negate).measurableEmbedding f initialTiltBall
  rw [signCoordinates_preimage_initialTiltBall] at h
  have hn : (∫ y in initialTiltBall, f (signCoordinates negate y)) =
      ∫ y in initialTiltBall, -f y :=
    setIntegral_congr_fun initialTiltBall_measurable ho
  rw [hn, integral_neg] at h
  linarith

end Vienna08
