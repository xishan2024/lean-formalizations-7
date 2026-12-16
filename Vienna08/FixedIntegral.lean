module

public import Vienna08.Foundations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section


open scoped BigOperators
namespace Vienna08

abbrev Coord := Fin 15 → ℝ

def dot (a b : Coord) : ℝ := ∑ i, a i * b i

noncomputable def discriminant (a b : Coord) : ℝ :=
  (dot a b)^2 - dot a a * (dot b b - 1)

noncomputable def integrationEndpoint (a b : Coord) (plus : Bool) : ℝ :=
  max 0 ((dot a b + (if plus then 1 else -1) * Real.sqrt (discriminant a b)) / dot a a)

/-- Pointwise weight after integrating out the auxiliary scalar. -/
noncomputable def weight (a b : Coord) (c : Fin 15 → Coord) : Coord :=
  if a = 0 ∨ discriminant a b ≤ 0 then 0 else
    fun i => ∑ j : Fin 15,
      ((integrationEndpoint a b true)^(j.val + 1) -
       (integrationEndpoint a b false)^(j.val + 1)) /
       (j.val + 1 : ℕ) * c j i

/-- Affine candidate chart for the supplied basis. -/
noncomputable def affineState (B : Fin 15 → Operator) (q : Coord) : Operator :=
  fun i j => (if i = j then (1 : ℂ) / 4 else 0) + ∑ k, (q k : ℂ) * B k i j

def strictDomain (B : Fin 15 → Operator) : Set Coord :=
  {q | positiveDefinite (affineState B q) ∧
       positiveDefinite (partialTranspose (affineState B q))}

/-- Unproved, deliberately parameterized form of the manuscript's
    closest-state claim. The concrete basis, analytic weight, and
    relative entropy must replace the parameters in a complete proof.
    This is a definition of a proposition, not a theorem. -/
def IsClosestSeparable (D : Operator → Operator → ENNReal) (ρ candidate : Operator) : Prop :=
  isSeparable candidate ∧ ∀ S, isSeparable S → D ρ candidate ≤ D ρ S

end Vienna08
