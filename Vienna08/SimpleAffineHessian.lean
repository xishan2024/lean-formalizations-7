module
public import Vienna08.SimpleProjectiveAnalytic
public import Vienna08.AnalyticCurveHessian

@[expose] public section
open Filter Set Matrix
open scoped Topology ComplexOrder

namespace Vienna08
set_option maxHeartbeats 1600000

noncomputable def simpleAffineDir (v : SimpleAffineCoord) : Operator :=
  simpleAffineDensity v - simpleAffineDensity 0

theorem simpleAffineDensity_line (q v : SimpleAffineCoord) (t : ℝ) :
    simpleAffineDensity (q+t • v) = simpleAffineDensity q+t • simpleAffineDir v := by
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  rcases qubitZeroOrOne i₁ with rfl|rfl <;> rcases qubitZeroOrOne i₂ with rfl|rfl <;>
    rcases qubitZeroOrOne j₁ with rfl|rfl <;> rcases qubitZeroOrOne j₂ with rfl|rfl
  all_goals
    norm_num [simpleAffineDensity,simpleAffineDir,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Complex.real_smul] <;> ring

theorem simpleAffineDensity_hermitian (q : SimpleAffineCoord) :
    (simpleAffineDensity q).IsHermitian := by
  unfold Matrix.IsHermitian
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  rcases qubitZeroOrOne i₁ with rfl|rfl <;> rcases qubitZeroOrOne i₂ with rfl|rfl <;>
    rcases qubitZeroOrOne j₁ with rfl|rfl <;> rcases qubitZeroOrOne j₂ with rfl|rfl
  all_goals
    norm_num [simpleAffineDensity,Matrix.conjTranspose_apply,Complex.star_def]

theorem simpleAffineDir_hermitian (v : SimpleAffineCoord) :
    (simpleAffineDir v).IsHermitian :=
  (simpleAffineDensity_hermitian v).sub (simpleAffineDensity_hermitian 0)

theorem simpleAffineDir_ne_zero {v : SimpleAffineCoord} (hv : v ≠ 0) :
    simpleAffineDir v ≠ 0 := by
  intro h
  have h₁ := congrArg (fun q : Operator => (q (0,0) (0,0)).re) h
  have h₂ := congrArg (fun q : Operator => (q (0,1) (0,1)).re) h
  have h₃ := congrArg (fun q : Operator => (q (1,0) (1,0)).re) h
  have h₄ := congrArg (fun q : Operator => (q (0,0) (1,1)).re) h
  norm_num [simpleAffineDir, simpleAffineDensity, Matrix.sub_apply, Matrix.zero_apply,
    ← Complex.ofReal_div,← Complex.ofReal_add,← Complex.ofReal_sub] at h₁ h₂ h₃ h₄
  apply hv
  apply Prod.ext
  · change v.1=0; linarith
  apply Prod.ext
  · change v.2.1=0; linarith
  apply Prod.ext
  · change v.2.2.1=0; linarith
  · change v.2.2.2=0; linarith

theorem simpleAffineDensity_positive_line {q : SimpleAffineCoord}
    (hp : (simpleAffineDensity q).PosDef) (v : SimpleAffineCoord) :
    ∀ᶠ t : ℝ in 𝓝 0, (simpleAffineDensity q+t • simpleAffineDir v).PosDef := by
  let A := simpleAffineDensity q
  let V := simpleAffineDir v
  have hO : IsOpen {t : ℝ | positiveDefinite (A+t • V)} := by
    apply isOpen_positiveDefinite_family
    · intro i j
      simp only [Matrix.add_apply,Matrix.smul_apply]; fun_prop
    · intro t
      exact hermitian_iff_matrix.mpr
        (hp.isHermitian.add ((simpleAffineDir_hermitian v).smul (IsSelfAdjoint.all _)))
  have h0 : (0 : ℝ) ∈ {t : ℝ | positiveDefinite (A+t • V)} := by
    change positiveDefinite (A+0 • V)
    rw [zero_smul,add_zero]
    exact positiveDefinite_iff_matrix.mpr hp
  have hn : ∀ᶠ t : ℝ in 𝓝 0, positiveDefinite (A+t • V) := hO.mem_nhds h0
  exact hn.mono (fun _ ht => positiveDefinite_iff_matrix.mp ht)

theorem simpleAffineObjective_curvature_pos {u : ℝ} {q v : SimpleAffineCoord}
    (hu : SimpleParameter u) (hA : (simpleAffineDensity q).PosDef)
    (hf : AnalyticAt ℝ (fun z => simpleAffineObjective (u,z)) q) (hv : v ≠ 0) :
    0 < (fderiv ℝ (fderiv ℝ fun z => simpleAffineObjective (u,z)) q v) v := by
  have h := analytic_line_has_second (v := v) hf
  have he : (fun t : ℝ => simpleAffineObjective (u,q+t • v)) =
      (fun t : ℝ => -traceLog (simpleSpectrumFamily u) (simpleAffineDensity q+t • simpleAffineDir v)) := by
    funext t
    unfold simpleAffineObjective
    rw [simpleAffineDensity_line]
  rw [he] at h
  have hs := hasDerivAt_deriv_negTraceLog_line (ρ:=simpleSpectrumFamily u) hA
    (simpleAffineDensity_positive_line hA v)
  rw [h.unique hs]
  exact traceLogCurvature_pos (positiveDefinite_iff_matrix.mp (simpleSpectrumFamily_positiveDefinite hu))
    hA (simpleAffineDir_hermitian v) (simpleAffineDir_ne_zero hv)

end Vienna08
