module
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section
namespace Vienna08
open scoped Topology

theorem lowRank_hasFDerivAt_fixedLeft
    {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : P × X → Y} {p : P} {x : X}
    (hR : DifferentiableAt ℝ R (p,x)) :
    HasFDerivAt (fun w : X => R (p,w))
      ((fderiv ℝ R (p,x)).comp (ContinuousLinearMap.inr ℝ P X)) x := by
  let V := ContinuousLinearMap.inr ℝ P X
  have hV : HasFDerivAt (fun w : X => (p,w)) V x := by
    have hEq : (fun w : X => (p,w)) = (fun w => (p,0)+V w) := by
      funext w
      change _ = (p+0,0+w)
      simp
    rw [hEq]
    exact V.hasFDerivAt.const_add _
  exact hR.hasFDerivAt.comp x hV

end Vienna08
