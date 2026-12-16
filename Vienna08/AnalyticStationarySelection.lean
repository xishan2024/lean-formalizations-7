module
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
open Filter
open scoped Topology
namespace Vienna08
set_option maxHeartbeats 600000

/-- A continuous selection of zeros of analytic stationary equations is
analytic near any selected point where the joint parameter/equation map
has invertible derivative. -/
theorem analyticStationarySelection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : ℝ × E → E) (z : ℝ → E) (u : ℝ)
    (i : (ℝ × E) ≃L[ℝ] (ℝ × E))
    (ha : AnalyticAt ℝ (fun y : ℝ × E => (y.1,g y)) (u,z u))
    (hd : HasStrictFDerivAt (fun y : ℝ × E => (y.1,g y)) i.toContinuousLinearMap (u,z u))
    (hc : ContinuousAt z u) (hz : g (u,z u) = 0)
    (hnear : ∀ᶠ t in 𝓝 u, g (t,z t) = 0) :
    AnalyticAt ℝ z u := by
  let F := fun y : ℝ × E => (y.1,g y)
  let P := hd.toOpenPartialHomeomorph F
  have hsrc := hd.mem_toOpenPartialHomeomorph_source
  change (u,z u) ∈ P.source at hsrc
  have hv : AnalyticAt ℝ P.symm (u,(0 : E)) := by
    have hp := P.analyticAt_symm' hsrc (show AnalyticAt ℝ P (u,z u) from ha)
      (show fderiv ℝ P (u,z u)=i from hd.hasFDerivAt.fderiv)
    change AnalyticAt ℝ P.symm (u,g (u,z u)) at hp
    rwa [hz] at hp
  let j : ℝ →L[ℝ] (ℝ × E) := (ContinuousLinearMap.id ℝ ℝ).prod 0
  have hline : AnalyticAt ℝ j u := (j.hasFPowerSeriesAt u).analyticAt
  have hPj : AnalyticAt ℝ (P.symm ∘ j) u := AnalyticAt.comp (f := j) (x := u) hv hline
  let snd := ContinuousLinearMap.snd ℝ ℝ E
  have hcomp : AnalyticAt ℝ (snd ∘ P.symm ∘ j) u :=
    AnalyticAt.comp (f := P.symm ∘ j) (x := u) (snd.hasFPowerSeriesAt _).analyticAt hPj
  apply hcomp.congr
  have ht : Tendsto (fun t : ℝ => (t,z t)) (𝓝 u) (𝓝 (u,z u)) :=
    continuousAt_id.tendsto.prodMk_nhds hc.tendsto
  filter_upwards [ht (P.open_source.mem_nhds hsrc),hnear] with t hs ht'
  have hp := P.left_inv hs
  change P.symm (t,g (t,z t)) = (t,z t) at hp
  rw [ht'] at hp
  exact congrArg Prod.snd hp

end Vienna08
