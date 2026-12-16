module

public import Vienna08.SpectralLogDerivative
public import Vienna08.TiltedLimit

@[expose] public section

open Set Matrix
open scoped ComplexOrder

namespace Vienna08
set_option maxHeartbeats 700000

noncomputable def eigenbasisLogDerivative (U : unitary Operator) (s : Basis → ℝ)
    (V : Operator) : Operator :=
  let φ := (Unitary.conjStarAlgAut ℂ Operator U).toAlgEquiv
  φ (spectralDividedDifference s (φ.symm V))

theorem dLog_of_eigenbasis {A : Operator} (hA : A.PosDef)
    (U : unitary Operator) (s : Basis → ℝ) (hs : ∀ i, 0 < s i)
    (h : A = Unitary.conjStarAlgAut ℂ Operator U (diagonal fun i => (s i : ℂ)))
    (V : Operator) : dLog A V = eigenbasisLogDerivative U s V := by
  let φ := (Unitary.conjStarAlgAut ℂ Operator U).toAlgEquiv
  have hV : (Unitary.conjStarAlgAut ℂ Operator U) (φ.symm V) = V := φ.apply_symm_apply V
  have hA' : (Unitary.conjStarAlgAut ℂ Operator U (diagonal fun i => (s i : ℂ))).PosDef :=
    h ▸ hA
  have hh := dLog_spectral U s hs hA' (φ.symm V)
  rw [hV, ← h] at hh
  exact hh

theorem exists_positive_eigenbasis {A : Operator} (hA : A.PosDef) :
    ∃ (U : unitary Operator) (s : Basis → ℝ), (∀ i, 0 < s i) ∧
      A = Unitary.conjStarAlgAut ℂ Operator U (diagonal fun i => (s i : ℂ)) := by
  refine ⟨hA.isHermitian.eigenvectorUnitary, hA.isHermitian.eigenvalues, hA.eigenvalues_pos, ?_⟩
  exact hA.isHermitian.spectral_theorem

/-- The actual inverse optimizer graph expressed by two unitary
diagonalizations and scalar divided logarithms. This is an exact graph
identity; a uniform bound on connected components is not asserted. -/
theorem inverseTiltedPath_iff_spectralGraph {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (y q : Coord) :
    q = inverseTiltedPath hρ y t ↔
      ∃ (U W : unitary Operator) (s r : Basis → ℝ),
        q ∈ strictDomain pauliBasis ∧
        (∀ i, 0 < s i) ∧ (∀ i, 0 < r i) ∧
        affineState pauliBasis q =
          Unitary.conjStarAlgAut ℂ Operator U (diagonal fun i => (s i : ℂ)) ∧
        partialTranspose (affineState pauliBasis q) =
          Unitary.conjStarAlgAut ℂ Operator W (diagonal fun i => (r i : ℂ)) ∧
        ∀ i : Fin 15,
          let V := chartDirection pauliBasis (Pi.single i 1)
          let D := eigenbasisLogDerivative U s V
          let E := eigenbasisLogDerivative W r (partialTranspose V);
          -(D.trace.re) - E.trace.re - t * (ρ * D).trace.re = y i := by
  have bridge (hq : q ∈ strictDomain pauliBasis)
      (U W : unitary Operator) (s r : Basis → ℝ)
      (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i)
      (h₁ : affineState pauliBasis q =
          Unitary.conjStarAlgAut ℂ Operator U (diagonal fun i => (s i : ℂ)))
      (h₂ : partialTranspose (affineState pauliBasis q) =
          Unitary.conjStarAlgAut ℂ Operator W (diagonal fun i => (r i : ℂ))) (i : Fin 15) :
      let V := chartDirection pauliBasis (Pi.single i 1)
      let D := eigenbasisLogDerivative U s V
      let E := eigenbasisLogDerivative W r (partialTranspose V);
      tiltedGradient ρ t q i = -(D.trace.re) - E.trace.re - t * (ρ * D).trace.re := by
    dsimp only [tiltedGradient, tiltedDirectional]
    rw [dLog_of_eigenbasis (positiveDefinite_iff_matrix.mp hq.1) U s hs h₁,
      dLog_of_eigenbasis (positiveDefinite_iff_matrix.mp hq.2) W r hr h₂]
  constructor
  · intro h
    have hq : q ∈ strictDomain pauliBasis := h.symm ▸ (inverseTiltedPath_min hρ y t ht).1
    obtain ⟨U,s,hs,h₁⟩ := exists_positive_eigenbasis (positiveDefinite_iff_matrix.mp hq.1)
    obtain ⟨W,r,hr,h₂⟩ := exists_positive_eigenbasis (positiveDefinite_iff_matrix.mp hq.2)
    refine ⟨U,W,s,r,hq,hs,hr,h₁,h₂,fun i => ?_⟩
    refine (bridge hq U W s r hs hr h₁ h₂ i).symm.trans ?_
    rw [h]
    exact congrFun (by simpa [inverseTiltedPath, ht] using tiltedGradient_apply_inverse hρ ht y) i
  · rintro ⟨U,W,s,r,hq,hs,hr,h₁,h₂,he⟩
    have hGrad : tiltedGradient ρ t q = y := by
      funext i
      exact (bridge hq U W s r hs hr h₁ h₂ i).trans (he i)
    have hInv := tiltedGradientInverse_apply_gradient hρ ht ⟨q,hq⟩
    rw [show tiltedGradient ρ t (⟨q,hq⟩ : strictDomain pauliBasis).val = y from hGrad] at hInv
    simpa [inverseTiltedPath, ht] using congrArg Subtype.val hInv.symm

end Vienna08
