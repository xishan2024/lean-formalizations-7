module

public import Vienna08.EntropyObjective
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

open Matrix Set Filter
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace Vienna08

noncomputable def clippedLog (n : ℕ) (x : ℝ) : ℝ :=
  Real.log (max (1 / ((n : ℝ) + 1)) x)

theorem continuous_clippedLog (n : ℕ) : Continuous (clippedLog n) := by
  apply (continuous_const.max continuous_id).log
  intro x
  exact (lt_of_lt_of_le (by positivity : 0 < 1 / ((n : ℝ) + 1)) (le_max_left _ x)).ne'

noncomputable def clippedEntropyObjective (ρ : Operator) (n : ℕ) (q : Coord) : ℝ :=
  -(ρ * cfc (clippedLog n) (affineState pauliBasis q)).trace.re

theorem continuous_clippedEntropyObjective (ρ : Operator) (n : ℕ) :
    Continuous (clippedEntropyObjective ρ n) := by
  have hc : ContinuousOn (fun q => cfc (clippedLog n) (affineState pauliBasis q)) (Set.univ : Set Coord) :=
    ContinuousOn.cfc_of_mem_nhdsSet (clippedLog n) univ_mem
      (continuous_matrix (continuous_affineState_entry pauliBasis)).continuousOn
      (fun q _ => (hermitian_iff_matrix.mp (affinePauli_hermitian q)).isSelfAdjoint)
      (continuous_clippedLog n).continuousOn
  have hB : Continuous (fun q => ρ * cfc (clippedLog n) (affineState pauliBasis q)) :=
    continuous_const.mul (continuousOn_univ.mp hc)
  unfold clippedEntropyObjective
  apply Continuous.neg
  apply Complex.continuous_re.comp
  unfold Matrix.trace Matrix.diag
  exact continuous_finsetSum _ fun i _ => (operatorEntry i i).continuous.comp hB

noncomputable def extendedEntropyObjective (ρ : Operator) (q : Coord) : EReal :=
  ⨆ n : ℕ, (clippedEntropyObjective ρ n q : EReal)

theorem lowerSemicontinuous_extendedEntropyObjective (ρ : Operator) :
    LowerSemicontinuous (extendedEntropyObjective ρ) := by
  rw [← lowerSemicontinuousOn_univ_iff]
  exact lowerSemicontinuousOn_iSup fun n =>
    (continuous_coe_real_ereal.comp (continuous_clippedEntropyObjective ρ n)).continuousOn.lowerSemicontinuousOn

theorem clippedEntropy_le {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : positiveDefinite (affineState pauliBasis q)) (n : ℕ) :
    clippedEntropyObjective ρ n q ≤ entropyObjective ρ q := by
  let A := affineState pauliBasis q
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq
  let U := hA.isHermitian.eigenvectorUnitary
  let d : Basis → ℂ := fun i => (clippedLog n (hA.isHermitian.eigenvalues i) -
    Real.log (hA.isHermitian.eigenvalues i) : ℝ)
  have hd : (Matrix.diagonal d).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    have h := Real.log_le_log (hA.eigenvalues_pos i)
      (le_max_right (1 / ((n : ℝ) + 1)) (hA.isHermitian.eigenvalues i))
    exact Complex.nonneg_iff.mpr ⟨by simpa [d, clippedLog] using sub_nonneg.mpr h, by simp [d]⟩
  have hdiff : cfc (clippedLog n) A - resolventLog A =
      Unitary.conjStarAlgAut ℂ Operator U (Matrix.diagonal d) := by
    rw [resolventLog_eq_cfc hA, hA.isHermitian.cfc_eq]
    simp only [Matrix.IsHermitian.cfc, Function.comp_apply]
    rw [← map_sub]
    apply congrArg
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij, d, Complex.ofReal_sub]
  have hpsd : (cfc (clippedLog n) A - resolventLog A).PosSemidef := by
    rw [hdiff, Unitary.conjStarAlgAut_apply]
    exact hd.mul_mul_conjTranspose_same _
  have hu := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hρ hpsd)).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hu
  change -(ρ * cfc (clippedLog n) A).trace.re ≤ -(ρ * resolventLog A).trace.re
  linarith

theorem extendedEntropyObjective_strict {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : positiveDefinite (affineState pauliBasis q)) :
    extendedEntropyObjective ρ q = (entropyObjective ρ q : EReal) := by
  apply le_antisymm
  · exact iSup_le fun n => EReal.coe_le_coe_iff.mpr (clippedEntropy_le hρ hq n)
  · let A := affineState pauliBasis q
    have hA : A.PosDef := positiveDefinite_iff_matrix.mp hq
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset Basis)
      hA.isHermitian.eigenvalues Finset.univ_nonempty
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hA.eigenvalues_pos i)
    have he : cfc (clippedLog n) A = resolventLog A := by
      rw [resolventLog_eq_cfc hA, ← hA.isHermitian.cfc_eq]
      apply cfc_congr
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨j,rfl⟩
      unfold clippedLog
      rw [max_eq_right ((hn.le).trans (hi j (Finset.mem_univ j)))]
    have heq : entropyObjective ρ q = clippedEntropyObjective ρ n q := by
      change -(ρ * resolventLog A).trace.re = -(ρ * cfc (clippedLog n) A).trace.re
      rw [he]
    rw [heq]
    exact le_iSup (fun n : ℕ => (clippedEntropyObjective ρ n q : EReal)) n

end Vienna08
