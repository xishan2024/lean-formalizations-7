module
public import Vienna08.LowRankPairedTail

@[expose] public section

open Matrix Set MeasureTheory

open scoped ComplexOrder

namespace Vienna08

theorem rank_supportColumns_le_resolventColumns (ρ A : Operator) {u v : ℝ}
    (huv : u ≠ v) (hu : IsUnit (logSegment A u)) (hv : IsUnit (logSegment A v)) :
    (Matrix.fromCols ρ (A*ρ)).rank ≤
      (Matrix.fromCols ((logSegment A u)⁻¹*ρ) ((logSegment A v)⁻¹*ρ)).rank := by
  let U := logSegment A u
  let V := logSegment A v
  have hU : U*U⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hV : V*V⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hv)
  have hcomm : U*V = V*U := by
    dsimp [U,V,logSegment]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one, smul_smul]
    module
  have hfirst : U*V*(U⁻¹*ρ) = V*ρ := by
    rw [hcomm, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]
  have hsecond : U*V*(V⁻¹*ρ) = U*ρ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul]
  let a := u/(u-v)
  let b := -v/(u-v)
  let c := (u-1)/(u-v)
  let d := (1-v)/(u-v)
  have hA : a • (V*ρ) + b • (U*ρ) = ρ := by
    dsimp [U,V,logSegment]
    simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,smul_add,smul_smul]
    have h₁ : a*(1-v) + b*(1-u) = 1 := by dsimp [a,b]; field_simp; ring
    have h₂ : a*v + b*u = 0 := by dsimp [a,b]; field_simp; ring
    calc
      _ = (a*(1-v)+b*(1-u)) • ρ + (a*v+b*u) • (A*ρ) := by module
      _ = _ := by rw [h₁,h₂]; simp
  have hB : c • (V*ρ) + d • (U*ρ) = A*ρ := by
    dsimp [U,V,logSegment]
    simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,smul_add,smul_smul]
    have h₁ : c*(1-v) + d*(1-u) = 0 := by dsimp [c,d]; field_simp; ring
    have h₂ : c*v + d*u = 1 := by dsimp [c,d]; field_simp; ring
    calc
      _ = (c*(1-v)+d*(1-u)) • ρ + (c*v+d*u) • (A*ρ) := by module
      _ = _ := by rw [h₁,h₂]; simp
  let M := Matrix.fromCols (U⁻¹*ρ) (V⁻¹*ρ)
  let N := Matrix.fromBlocks (a • (1 : Operator)) (c • (1 : Operator))
    (b • (1 : Operator)) (d • (1 : Operator))
  have hEq : (U*V*M)*N = Matrix.fromCols ρ (A*ρ) := by
    dsimp [M,N]
    rw [Matrix.mul_fromCols,hfirst,hsecond,Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_smul,Matrix.mul_one,hA,hB]
  rw [← hEq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)


theorem lowRank_integrableOn_inverseTiltedSpeed_tail_of_supportColumns
    {ρ : Operator} (hρ : ρ.PosSemidef) {K : Set Coord}
    (hK : IsCompact K) (hPPT : K ⊆ pptPauliDomain)
    (hspan : ∀ q ∈ K, 3 ≤ (Matrix.fromCols ρ ((affineState pauliBasis q)*ρ)).rank)
    (hpaths : ∀ y ∈ initialTiltBall, ∀ t ≥ (1 : ℝ), inverseTiltedPath hρ y t ∈ K) :
    IntegrableOn (fun z : ℝ × Coord => ‖deriv (inverseTiltedPath hρ z.2) z.1‖)
      (Ioi 1 ×ˢ initialTiltBall) ((volume : Measure ℝ).prod (volume : Measure Coord)) := by
  apply lowRank_integrableOn_inverseTiltedSpeed_tail_of_compactSpan hρ hK hPPT _ hpaths
  intro q hq u hu
  let A := affineState pauliBasis q
  have hA : A.PosSemidef := positiveSemidefinite_iff_matrix.mp (hPPT hq).1.1
  have h := rank_supportColumns_le_resolventColumns ρ A (u := u) (v := u+1/4)
    (by intro he; linarith) (logSegment_posDef_psd hA (by linarith [hu.1])
      (by linarith [hu.2])).isUnit
    (logSegment_posDef_psd hA (by linarith [hu.1]) (by linarith [hu.2])).isUnit
  exact (hspan q hq).trans h

end Vienna08
