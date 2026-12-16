module

public import Vienna08.InitialPauliSigns
public import Vienna08.InitialMinimizerSymmetry

@[expose] public section

open Matrix Set MeasureTheory
open scoped BigOperators ComplexOrder

namespace Vienna08

theorem pauliProduct_selfAdjoint (a b : Fin 4) :
    (pauliProduct a b)ᴴ = pauliProduct a b := by
  ext i j
  exact (pauliProduct_hermitian a b j i).symm

theorem pauliBasis_conjugate (a b : Fin 4) (k : Fin 15) :
    pauliProduct a b * pauliBasis k * pauliProduct a b =
      if conjugationCoordinateNeg a b k then -pauliBasis k else pauliBasis k := by
  have he : pauliBasis k = (((1 / 2 : ℝ) : ℂ)) •
      pauliProduct (pauliFirst k) (pauliSecond k) := rfl
  rw [he, Matrix.mul_smul, Matrix.smul_mul, pauliProduct_conjugate]
  unfold conjugationCoordinateNeg
  split <;> simp

theorem pauliBasis_partialTranspose (k : Fin 15) :
    partialTranspose (pauliBasis k) =
      if (pauliSecond k).val = 2 then -pauliBasis k else pauliBasis k := by
  have he : pauliBasis k = (((1 / 2 : ℝ) : ℂ)) •
      pauliProduct (pauliFirst k) (pauliSecond k) := rfl
  rw [he]
  change ((1 / 2 : ℝ) : ℂ) • partialTranspose (pauliProduct (pauliFirst k) (pauliSecond k)) = _
  rw [pauliProduct_partialTranspose]
  split <;> simp

theorem maximallyMixed_eq_smul_one : maximallyMixed = (1 / 4 : ℂ) • (1 : Operator) := by
  ext i j
  by_cases h : i = j <;> simp [maximallyMixed, Matrix.one_apply, h]

theorem affineState_eq_mixed_add_sum (q : Coord) :
    affineState pauliBasis q = maximallyMixed + ∑ k, (q k : ℂ) • pauliBasis k := by
  ext i j
  simp [affineState, maximallyMixed, Matrix.sum_apply]

theorem pt_affineState_eq_mixed_add_sum (q : Coord) :
    partialTranspose (affineState pauliBasis q) =
      maximallyMixed + ∑ k, (q k : ℂ) • partialTranspose (pauliBasis k) := by
  rw [affineState_eq_mixed_add_sum]
  ext i j
  have hm : maximallyMixed (i.1, j.2) (j.1, i.2) = maximallyMixed i j :=
    congrFun (congrFun partiallyTransposed_mixed i) j
  simp only [partialTranspose, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, hm]

theorem pauliProduct_conjAffine_pair (a b : Fin 4) (q : Coord) :
    affineState pauliBasis (signCoordinates (conjugationCoordinateNeg a b) q) =
      pauliProduct a b * affineState pauliBasis q * pauliProduct a b := by
  simp only [affineState_eq_mixed_add_sum, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have hc : pauliProduct a b * maximallyMixed * pauliProduct a b = maximallyMixed := by
    rw [maximallyMixed_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      pauliProduct_square]
  rw [hc]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pauliBasis_conjugate, signCoordinates_apply]
  cases h : conjugationCoordinateNeg a b k <;> simp [h]

theorem pauliProduct_conjPTAffine_pair (a b : Fin 4) (q : Coord) :
    partialTranspose (affineState pauliBasis (signCoordinates (conjugationCoordinateNeg a b) q)) =
      pauliProduct a b * partialTranspose (affineState pauliBasis q) * pauliProduct a b := by
  simp only [pt_affineState_eq_mixed_add_sum, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have hc : pauliProduct a b * maximallyMixed * pauliProduct a b = maximallyMixed := by
    rw [maximallyMixed_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      pauliProduct_square]
  rw [hc]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [signCoordinates_apply, pauliBasis_partialTranspose]
  cases h : conjugationCoordinateNeg a b k <;> by_cases hp : (pauliSecond k).val = 2 <;>
    simp [h, hp, pauliBasis_conjugate]

theorem pauliProduct_mulVec_injective (a b : Fin 4) :
    Function.Injective (pauliProduct a b).mulVec := by
  intro x y h
  have h' := congrArg (pauliProduct a b).mulVec h
  simpa only [Matrix.mulVec_mulVec, pauliProduct_square, Matrix.one_mulVec] using h'

theorem pauliProduct_conjugate_posDef {A : Operator} (hA : A.PosDef) (a b : Fin 4) :
    (pauliProduct a b * A * pauliProduct a b).PosDef := by
  simpa only [pauliProduct_selfAdjoint] using
    hA.conjTranspose_mul_mul_same (pauliProduct_mulVec_injective a b)

theorem signPauli_strict (a b : Fin 4) {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    signCoordinates (conjugationCoordinateNeg a b) q ∈ strictDomain pauliBasis := by
  change positiveDefinite (affineState pauliBasis _) ∧
    positiveDefinite (partialTranspose (affineState pauliBasis _))
  rw [pauliProduct_conjPTAffine_pair, pauliProduct_conjAffine_pair]
  exact ⟨positiveDefinite_iff_matrix.mpr
      (pauliProduct_conjugate_posDef (positiveDefinite_iff_matrix.mp hq.1) a b),
    positiveDefinite_iff_matrix.mpr
      (pauliProduct_conjugate_posDef (positiveDefinite_iff_matrix.mp hq.2) a b)⟩

theorem pauliProduct_conjugate_det (a b : Fin 4) (A : Operator) :
    (pauliProduct a b * A * pauliProduct a b).det = A.det := by
  have hu : (pauliProduct a b).det * (pauliProduct a b).det = 1 := by
    rw [← Matrix.det_mul, pauliProduct_square, Matrix.det_one]
  simp only [Matrix.det_mul]
  calc
    (pauliProduct a b).det * A.det * (pauliProduct a b).det =
      A.det * ((pauliProduct a b).det * (pauliProduct a b).det) := by ring
    _ = A.det := by rw [hu, mul_one]

theorem signPauli_initialObjective (ρ : Operator) (a b : Fin 4) (y q : Coord) :
    tiltedObjective ρ 0 (signCoordinates (conjugationCoordinateNeg a b) y)
      (signCoordinates (conjugationCoordinateNeg a b) q) = tiltedObjective ρ 0 y q := by
  unfold tiltedObjective logDet
  rw [pauliProduct_conjPTAffine_pair, pauliProduct_conjAffine_pair]
  simp only [pauliProduct_conjugate_det, dot_signCoordinates, zero_mul]

theorem initialMinimizer_coord_integral_zero {ρ : Operator} (hρ : ρ.PosSemidef)
    (k : Fin 15) :
    (∫ y in initialTiltBall, (tiltedGradientInverse hρ (le_refl 0) y).val k) = 0 := by
  have h (a b : Fin 4) (hflip : conjugationCoordinateNeg a b k = true) :
      (∫ y in initialTiltBall, (tiltedGradientInverse hρ (le_refl 0) y).val k) = 0 :=
    initialMinimizer_coord_integral_zero_of_invariant hρ (conjugationCoordinateNeg a b)
      (fun _ => signPauli_strict a b) (fun y q _ => signPauli_initialObjective ρ a b y q) k hflip
  rcases conjugationCoordinateNeg_covers k with h₁ | h₂ | h₃ | h₄
  · exact h 1 0 h₁
  · exact h 3 0 h₂
  · exact h 0 1 h₃
  · exact h 0 3 h₄

end Vienna08
