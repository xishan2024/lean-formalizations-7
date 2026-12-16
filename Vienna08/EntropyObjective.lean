module

public import Vienna08.CentralPointLimit
public import Vienna08.TracePairing
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

@[expose] public section

open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace Vienna08

theorem density_matrix_trace {A : Operator} (hA : isDensity A) : A.trace = 1 := hA.2

theorem density_eigenvalue_le_one {A : Operator} (hA : isDensity A)
    (hH : A.IsHermitian) (i : Basis) : hH.eigenvalues i ≤ 1 := by
  have hn : ∀ j, 0 ≤ hH.eigenvalues j :=
    (positiveSemidefinite_iff_matrix.mp hA.1).eigenvalues_nonneg
  have hs := congrArg Complex.re (hH.trace_eq_sum_eigenvalues)
  rw [density_matrix_trace hA, Complex.one_re, Complex.re_sum] at hs
  change (1 : ℝ) = ∑ i, hH.eigenvalues i at hs
  rw [hs]
  exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)

theorem neg_resolventLog_psd {A : Operator} (hA : A.PosDef) (hd : isDensity A) :
    (-resolventLog A).PosSemidef := by
  rw [resolventLog_eq_cfc hA]
  let U := hA.isHermitian.eigenvectorUnitary
  let d : Basis → ℂ := fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)
  change (-(Unitary.conjStarAlgAut ℂ Operator U (Matrix.diagonal d))).PosSemidef
  rw [← map_neg]
  have hdiag : (-Matrix.diagonal d).PosSemidef := by
    have he : -Matrix.diagonal d = Matrix.diagonal (fun i => -d i) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [he, Matrix.posSemidef_diagonal_iff]
    intro i
    apply Complex.nonneg_iff.mpr
    have hl : 0 ≤ -(Real.log (hA.isHermitian.eigenvalues i)) :=
      neg_nonneg.mpr (Real.log_nonpos (hA.eigenvalues_pos i).le
        (density_eigenvalue_le_one hd hA.isHermitian i))
    exact ⟨by simpa [d, Complex.neg_re] using hl, by simp [d]⟩
  rw [Unitary.conjStarAlgAut_apply]
  exact hdiag.mul_mul_conjTranspose_same _

noncomputable def entropyObjective (ρ : Operator) (q : Coord) : ℝ :=
  -traceLog ρ (affineState pauliBasis q)

theorem entropyObjective_nonneg {ρ : Operator} (hρ : ρ.PosSemidef)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) : 0 ≤ entropyObjective ρ q := by
  have hA := positiveDefinite_iff_matrix.mp hq.1
  have hd : isDensity (affineState pauliBasis q) :=
    ⟨positiveDefinite_positiveSemidefinite hq.1, affinePauli_trace q⟩
  have h := Complex.nonneg_iff.mp (trace_mul_psd_nonneg hρ (neg_resolventLog_psd hA hd))
  unfold entropyObjective traceLog
  simpa only [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] using h.1

theorem continuousOn_logCFC_chart_of_positive {D : Set Coord}
    (hD : ∀ q ∈ D, positiveDefinite (affineState pauliBasis q)) :
    ContinuousOn (fun q => cfc Real.log (affineState pauliBasis q)) D := by
  have hs : (Ioi (0 : ℝ)) ∈ 𝓝ˢ (⋃ q ∈ D,
      spectrum ℝ (affineState pauliBasis q)) := by
    apply isOpen_Ioi.mem_nhdsSet.mpr
    intro a ha
    simp only [mem_iUnion] at ha
    obtain ⟨q, hq, ha⟩ := ha
    have hp := positiveDefinite_iff_matrix.mp (hD q hq)
    rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues] at ha
    obtain ⟨i,rfl⟩ := ha
    exact hp.eigenvalues_pos i
  exact ContinuousOn.cfc_of_mem_nhdsSet Real.log hs
    (continuous_matrix (continuous_affineState_entry pauliBasis)).continuousOn
    (fun q hq => (positiveDefinite_iff_matrix.mp (hD q hq)).isHermitian)
    (Real.continuousOn_log.mono fun a ha => ne_of_gt ha)

theorem entropyObjective_continuousOn_of_positive (ρ : Operator) {D : Set Coord}
    (hD : ∀ q ∈ D, positiveDefinite (affineState pauliBasis q)) :
    ContinuousOn (entropyObjective ρ) D := by
  have h : ContinuousOn (fun q => (ρ * cfc Real.log (affineState pauliBasis q)).trace.re) D := by
    let B := fun q => ρ * cfc Real.log (affineState pauliBasis q)
    have hB : ContinuousOn B D :=
      continuousOn_const.mul (continuousOn_logCFC_chart_of_positive hD)
    apply Complex.continuous_re.comp_continuousOn
    unfold Matrix.trace Matrix.diag
    exact continuousOn_finsetSum _ fun i _ => (operatorEntry i i).continuous.comp_continuousOn hB
  refine h.neg.congr ?_
  intro q hq
  unfold entropyObjective traceLog
  change -(ρ * resolventLog (affineState pauliBasis q)).trace.re =
    -(ρ * cfc Real.log (affineState pauliBasis q)).trace.re
  rw [resolventLog_eq_cfc (positiveDefinite_iff_matrix.mp (hD q hq))]
  rw [(positiveDefinite_iff_matrix.mp (hD q hq)).isHermitian.cfc_eq]

theorem entropyObjective_continuousOn (ρ : Operator) :
    ContinuousOn (entropyObjective ρ) (strictDomain pauliBasis) :=
  entropyObjective_continuousOn_of_positive ρ (fun _ hq => hq.1)

theorem exists_min_entropy_barrier {ρ : Operator} (hρ : ρ.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) : ∃ q ∈ strictDomain pauliBasis,
      IsMinOn (barrierObjective (entropyObjective ρ) ε) (strictDomain pauliBasis) q :=
  exists_min_barrierObjective (entropyObjective_continuousOn ρ) hε
    (fun _ hq => entropyObjective_nonneg hρ hq)

end Vienna08
