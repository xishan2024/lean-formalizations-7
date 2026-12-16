module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

open Filter
open scoped Topology

namespace Vienna08

/-- A system of analytic equations stable under a curve's infinitesimal
derivative vanishes on the curve near an initial common zero. -/
theorem analytic_flow_of_stable_equations {P K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (S : Set P) (next : P → P) (f : P → K → K) (z : K)
    (ha : ∀ p ∈ S, AnalyticAt K (f p) z)
    (hS : ∀ p ∈ S, next p ∈ S)
    (hD : ∀ p ∈ S, deriv (f p) =ᶠ[𝓝 z] f (next p))
    (hz : ∀ p ∈ S, f p z=0) {p : P} (hp : p∈S) :
    ∀ᶠ t in 𝓝 z, f p t=0 := by
  have hI (n : ℕ) (q : P) (hq : q ∈ S) :
      iteratedDeriv n (f q) z=0 := by
    induction n generalizing q with
    | zero => simpa only [iteratedDeriv_zero] using hz q hq
    | succ n ih =>
      rw [iteratedDeriv_succ',Filter.EventuallyEq.iteratedDeriv_eq n (hD q hq)]
      exact ih (next q) (hS q hq)
  apply analyticOrderAt_eq_top.mp
  apply ENat.eq_top_iff_forall_ge.mpr
  intro n
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha p hp)).mpr
    (fun k _ => hI k p hp)

end Vienna08
