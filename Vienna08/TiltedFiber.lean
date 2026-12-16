module

public import Vienna08.TiltedParameter
public import Vienna08.AdjugateCoefficients

@[expose] public section

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder

namespace Vienna08

noncomputable def manuscriptWeight (ρ : Operator) (q : Coord) : Coord :=
  let a := entropyForce ρ q
  let b := tiltedGradient ρ 0 q
  weight a b (adjugateCoefficient (hessianMatrix ρ 0 q) (entropyHessianMatrix ρ q) a)

theorem manuscriptScalarFiber_eq (ρ : Operator) (q : Coord) :
    scalarFiber (entropyForce ρ q) (tiltedGradient ρ 0 q) =
      {t | 0 ≤ t ∧ dot (tiltedGradient ρ t q) (tiltedGradient ρ t q) ≤ 1} := by
  ext t
  have hh : tiltedGradient ρ t q =
      (fun i => tiltedGradient ρ 0 q i - t * entropyForce ρ q i) := by
    rw [tiltedGradient_eq_barrier_sub_force]
    rfl
  simp only [scalarFiber, Set.mem_setOf_eq, hh]

theorem integral_tiltedAdjugateMotion (ρ : Operator) (q : Coord) (i : Fin 15) :
    (∫ t in {t | 0 ≤ t ∧ dot (tiltedGradient ρ t q) (tiltedGradient ρ t q) ≤ 1},
      (((hessianMatrix ρ t q).adjugate) *ᵥ entropyForce ρ q) i) =
      manuscriptWeight ρ q i := by
  rw [← manuscriptScalarFiber_eq]
  unfold manuscriptWeight
  rw [← integral_adjugateMotion_on_scalarFiber]
  have heq : (fun t : ℝ => (((hessianMatrix ρ t q).adjugate) *ᵥ entropyForce ρ q) i) =
      fun t => (((hessianMatrix ρ 0 q + t • entropyHessianMatrix ρ q).adjugate) *ᵥ entropyForce ρ q) i := by
    funext t
    exact congrArg (fun M : Matrix (Fin 15) (Fin 15) ℝ => (M.adjugate *ᵥ entropyForce ρ q) i)
      (hessianMatrix_eq_pencil ρ t q)
  rw [heq]

end Vienna08
