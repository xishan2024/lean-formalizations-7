module

public import Vienna08.DiagonalLogIntegral
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.Matrix

@[expose] public section

open scoped ComplexOrder Matrix.Norms.Elementwise
open Matrix

namespace Vienna08

noncomputable local instance : NormedAddCommGroup Operator := Matrix.normedAddCommGroup
noncomputable local instance : NormedSpace ℂ Operator := Matrix.normedSpace
noncomputable local instance : NormedSpace ℝ Operator := Matrix.normedSpace
noncomputable local instance : ENormedAddMonoid Operator :=
  inferInstanceAs (ENormedAddMonoid (Basis → Basis → ℂ))

noncomputable def logIntegrand (A : Operator) (u : ℝ) : Operator :=
  (A - 1) * (logSegment A u)⁻¹

theorem logIntegrand_intervalIntegrable {A : Operator} (hA : A.PosDef) :
    IntervalIntegrable (logIntegrand A) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
  let l : Operator →ₗ[ℂ] Operator :=
    { toFun := fun M => (A - 1) * M
      map_add' := fun M N => Matrix.mul_add _ M N
      map_smul' := fun c M => Matrix.mul_smul _ _ _ }
  let L : Operator →L[ℂ] Operator := l.toContinuousLinearMap
  exact L.continuous.continuousOn.comp (continuousOn_logSegment_inv hA)
    (fun _ _ => Set.mem_univ _)

theorem resolventLog_integral {A : Operator} (hA : A.PosDef) :
    resolventLog A = ∫ u in (0 : ℝ)..1, logIntegrand A u := by
  ext i j
  let L₁ : (Basis → Basis → ℂ) →L[ℂ] (Basis → ℂ) := ContinuousLinearMap.proj i
  let L₂ : (Basis → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  let L : Operator →L[ℂ] ℂ := L₂.comp L₁
  exact L.intervalIntegral_comp_comm (logIntegrand_intervalIntegrable hA)

theorem logSegment_conj (U : unitary Operator) (A : Operator) (u : ℝ) :
    logSegment (Unitary.conjStarAlgAut ℂ Operator U A) u =
      Unitary.conjStarAlgAut ℂ Operator U (logSegment A u) := by
  let φ := (Unitary.conjStarAlgAut ℂ Operator U).toAlgEquiv.toAlgHom
  change (1 - u) • (1 : Operator) + u • φ A = φ ((1 - u) • (1 : Operator) + u • A)
  rw [map_add, φ.map_smul_of_tower, φ.map_smul_of_tower, map_one]

theorem logIntegrand_conj (U : unitary Operator) {A : Operator} (hA : A.PosDef)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    logIntegrand (Unitary.conjStarAlgAut ℂ Operator U A) u =
      Unitary.conjStarAlgAut ℂ Operator U (logIntegrand A u) := by
  let φ := (Unitary.conjStarAlgAut ℂ Operator U).toAlgEquiv
  have hp := (Matrix.isUnit_iff_isUnit_det (logSegment A u)).mp (logSegment_isUnit hA hu)
  have hi : (φ (logSegment A u))⁻¹ = φ ((logSegment A u)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, Matrix.mul_nonsing_inv _ hp, map_one]
  unfold logIntegrand
  rw [logSegment_conj U A u]
  change (φ A - 1) * (φ (logSegment A u))⁻¹ = φ ((A - 1) * (logSegment A u)⁻¹)
  rw [hi, map_mul, map_sub, map_one]

theorem resolventLog_conj (U : unitary Operator) {A : Operator} (hA : A.PosDef)
    (hUA : (Unitary.conjStarAlgAut ℂ Operator U A).PosDef) :
    resolventLog (Unitary.conjStarAlgAut ℂ Operator U A) =
      Unitary.conjStarAlgAut ℂ Operator U (resolventLog A) := by
  rw [resolventLog_integral hUA, resolventLog_integral hA]
  let L : Operator →L[ℂ] Operator :=
    (Unitary.conjStarAlgAut ℂ Operator U).toAlgEquiv.toLinearMap.toContinuousLinearMap
  change (∫ u in (0 : ℝ)..1, logIntegrand (Unitary.conjStarAlgAut ℂ Operator U A) u) =
    L (∫ u in (0 : ℝ)..1, logIntegrand A u)
  calc
    _ = ∫ u in (0 : ℝ)..1, L (logIntegrand A u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact logIntegrand_conj U hA ((Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ hu)
    _ = _ := L.intervalIntegral_comp_comm (logIntegrand_intervalIntegrable hA)

theorem resolventLog_eq_cfc {A : Operator} (hA : A.PosDef) :
    resolventLog A = hA.isHermitian.cfc Real.log := by
  let s := hA.isHermitian.eigenvalues
  let U := hA.isHermitian.eigenvectorUnitary
  let D : Operator := Matrix.diagonal (fun i => (s i : ℂ))
  have hs : ∀ i, 0 < s i := hA.eigenvalues_pos
  have hD : D.PosDef := Matrix.PosDef.diagonal (fun i =>
    Complex.pos_iff.mpr ⟨hs i, rfl⟩)
  have hspec : A = Unitary.conjStarAlgAut ℂ Operator U D := hA.isHermitian.spectral_theorem
  have hUA : (Unitary.conjStarAlgAut ℂ Operator U D).PosDef := hspec ▸ hA
  calc
    resolventLog A = resolventLog (Unitary.conjStarAlgAut ℂ Operator U D) := congrArg _ hspec
    _ = Unitary.conjStarAlgAut ℂ Operator U (resolventLog D) := resolventLog_conj U hD hUA
    _ = hA.isHermitian.cfc Real.log := by
      rw [show resolventLog D = Matrix.diagonal (fun i => (Real.log (s i) : ℂ)) from
        resolventLog_diagonal s hs]
      rfl

end Vienna08
