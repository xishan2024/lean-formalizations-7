module

public import Vienna08.Foundations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace Vienna08

/-- The manuscript's rational family, written in binary-product basis order.
    The middle weights are \(p+\delta\) at 01 and \(p-\delta\) at 10. -/
noncomputable def rho (p δ v u : ℝ) : Operator :=
  fun i j =>
    if i = j then
      if i = (0, 0) then (1 + (u : ℂ)) / (2 * (1 + (p : ℂ)))
      else if i = (0, 1) then ((p : ℂ) + δ) / (2 * (1 + (p : ℂ)))
      else if i = (1, 0) then ((p : ℂ) - δ) / (2 * (1 + (p : ℂ)))
      else (1 - (u : ℂ)) / (2 * (1 + (p : ℂ)))
    else if (i = (0, 0) ∧ j = (1, 1)) ∨ (i = (1, 1) ∧ j = (0, 0)) then
      (v : ℂ) / (2 * (1 + (p : ℂ)))
    else 0

noncomputable def repeatedSpectrumFamily (u : ℝ) : Operator :=
  rho (1 / 4) 0 (1 / 2) u

noncomputable def simpleSpectrumFamily (u : ℝ) : Operator :=
  rho (1 / 4) (1 / 8) (1 / 2) u

def RepeatedParameter (u : ℝ) : Prop :=
  0 < u ∧ u < Real.sqrt 3 / 2

def SimpleParameter (u : ℝ) : Prop :=
  0 < u ∧ u < 1 / 3

/-- Stationary conic for the symmetric family; this definition claims
    neither optimality nor the non-Liouvillian conclusion. -/
def stationaryConic (p v u x s : ℝ) : Prop :=
  (1 + p) * s^2 - u * (1 + x) * s + (1 + p - v) * x^2 + (1 - v) * x - p = 0

/-- Algebraic curve equations for the simple-spectrum extension
    after writing the optimizer in affine coordinates. -/
def simpleSpectrumCurve (p δ v u z w b r : ℝ) : Prop :=
  let κ := δ / (1 + p)
  z^2 - w^2 = κ^2 ∧
  (1 + p) * b^2 - u * b + (1 + 2*p) * z - v*w - p - (1+p) * κ^2 = 0 ∧
  r^2 * (1 - z)^2 = w^2 + b^2

end Vienna08
