module

public import Vienna08.LogDifferentiation

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix

namespace Vienna08

/-- The matrix of directional derivatives of the resolvent logarithm. -/
noncomputable def dLog (A V : Operator) : Operator :=
  fun i j => ∫ u in (0 : ℝ)..1, ((logSegment A u)⁻¹ * V * (logSegment A u)⁻¹) i j

noncomputable def traceLog (ρ A : Operator) : ℝ :=
  (Matrix.trace (ρ * resolventLog A)).re

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_traceLog {A : Operator} (hA : A.PosDef)
    (ρ V : Operator) :
    HasDerivAt (fun t : ℝ => traceLog ρ (A + t • V))
      (Matrix.trace (ρ * dLog A V)).re 0 := by
  have hs : HasDerivAt
      (fun t : ℝ => ∑ i : Basis, ∑ j : Basis, ρ i j * resolventLog (A + t • V) j i)
      (∑ i : Basis, ∑ j : Basis, ρ i j * dLog A V j i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_resolventLog_entry hA V j i).const_smul (ρ i j)
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
  simpa only [Function.comp_def, Complex.reCLM_apply, traceLog, Matrix.trace,
    Matrix.diag, Matrix.mul_apply] using h

end Vienna08
