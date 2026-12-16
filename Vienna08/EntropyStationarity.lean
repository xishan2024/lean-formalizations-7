module

public import Vienna08.EntropyMinimizer
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open Set Filter Matrix
open scoped BigOperators Topology ComplexOrder

namespace Vienna08

noncomputable def chartDirection (B : Fin 15 → Operator) (v : Coord) : Operator :=
  fun i j => ∑ k, (v k : ℂ) * B k i j

theorem affineState_add_direction (B : Fin 15 → Operator) (q v : Coord) (s : ℝ) :
    affineState B (q + s • v) = affineState B q + s • chartDirection B v := by
  ext i j
  simp only [affineState, chartDirection, Matrix.add_apply, Matrix.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.real_smul]
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem partialTranspose_add_direction (A V : Operator) (s : ℝ) :
    partialTranspose (A + s • V) = partialTranspose A + s • partialTranspose V := rfl

theorem entropyBarrier_stationary {ρ : Operator} {ε : ℝ}
    {q : Coord} (hq : q ∈ strictDomain pauliBasis)
    (hmin : IsMinOn (barrierObjective (entropyObjective ρ) ε) (strictDomain pauliBasis) q)
    (v : Coord) :
    let A := affineState pauliBasis q
    let V := chartDirection pauliBasis v
    (ρ * dLog A V).trace.re + ε * ((dLog A V).trace.re +
      (dLog (partialTranspose A) (partialTranspose V)).trace.re) = 0 := by
  let A := affineState pauliBasis q
  let V := chartDirection pauliBasis v
  let P := fun s : ℝ => q + s • v
  have hP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have hp0 : P 0 = q := by simp [P]
  have ht : Tendsto P (𝓝 0) (𝓝 q) := hp0 ▸ hP.continuousAt.tendsto
  have hnear : ∀ᶠ s in 𝓝 0, P s ∈ strictDomain pauliBasis := ht (strictPauliDomain_open.mem_nhds hq)
  have hline₁ : ∀ᶠ s : ℝ in 𝓝 0, (A + s • V).PosDef := hnear.mono fun s hs => by
    have hh : (affineState pauliBasis (q + s • v)).PosDef :=
      positiveDefinite_iff_matrix.mp hs.1
    rwa [affineState_add_direction] at hh
  have hline₂ : ∀ᶠ s : ℝ in 𝓝 0, (partialTranspose A + s • partialTranspose V).PosDef :=
    hnear.mono fun s hs => by
      have hh : (partialTranspose (affineState pauliBasis (q + s • v))).PosDef :=
        positiveDefinite_iff_matrix.mp hs.2
      rwa [affineState_add_direction, partialTranspose_add_direction] at hh
  have hA := positiveDefinite_iff_matrix.mp hq.1
  have hT := positiveDefinite_iff_matrix.mp hq.2
  have dF := (hasDerivAt_traceLog hA ρ V).neg
  have d₁ := hasDerivAt_negLogDet_line hA hline₁
  have d₂ := hasDerivAt_negLogDet_line hT hline₂
  have dFtotal := dF.add ((d₁.add d₂).const_mul ε)
  let F := fun s => barrierObjective (entropyObjective ρ) ε (P s)
  have heq : (fun s => -traceLog ρ (A + s • V) +
      ε * (-logDet (A + s • V) -
        logDet (partialTranspose A + s • partialTranspose V))) =ᶠ[𝓝 0] F := by
    filter_upwards [hnear] with s hs
    change _ = barrierObjective (entropyObjective ρ) ε (q + s • v)
    rw [barrierObjective_eq hs]
    unfold entropyObjective
    rw [affineState_add_direction, partialTranspose_add_direction]
    change _ = _
    ring
  have dd : HasDerivAt F
      (-(ρ * dLog A V).trace.re + ε * (-(dLog A V).trace.re +
        -(dLog (partialTranspose A) (partialTranspose V)).trace.re)) 0 := by
    apply dFtotal.congr_of_eventuallyEq
    filter_upwards [heq] with s hs
    change F s = -traceLog ρ (A + s • V) + ε * (-logDet (A + s • V) +
      -logDet (partialTranspose A + s • partialTranspose V))
    simpa only [sub_eq_add_neg] using hs.symm
  have hlocal : IsLocalMin F 0 := by
    change ∀ᶠ s in 𝓝 0, F 0 ≤ F s
    filter_upwards [hnear] with s hs
    have hs' : barrierObjective (entropyObjective ρ) ε q ≤
        barrierObjective (entropyObjective ρ) ε (P s) := hmin hs
    simpa only [F, hp0] using hs' 
  have hz := dd.deriv.symm.trans hlocal.deriv_eq_zero
  change (ρ * dLog A V).trace.re + ε * ((dLog A V).trace.re +
      (dLog (partialTranspose A) (partialTranspose V)).trace.re) = 0
  linarith

end Vienna08
