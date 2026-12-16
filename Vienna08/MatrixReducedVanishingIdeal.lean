module
public import Vienna08.ReducedCoordinateNullstellensatz
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
open Matrix
namespace Vienna08

variable {K B I : Type*} [Field K] [IsAlgClosed K] [CommRing B] [IsReduced B] [Algebra K B]
  [Fintype I] [DecidableEq I]

/-- Passing to invertible constant points loses no relation of an
invertible matrix over a reduced target. The inverse determinant
coordinate is included in the affine presentation. -/
theorem matrix_reduced_invertible_points_vanishing
    (V : Matrix I I B) (Vi : Matrix I I B) (hV : V*Vi=1)
    (p : MvPolynomial (I×I) K)
    (hp : ∀ P : Matrix I I K, IsUnit P →
      (∀ q : MvPolynomial (I×I) K, MvPolynomial.aeval (fun k : I×I => V k.1 k.2) q=0 →
        MvPolynomial.eval (fun k : I×I => P k.1 k.2) q=0) →
      MvPolynomial.eval (fun k : I×I => P k.1 k.2) p=0) :
    MvPolynomial.aeval (fun k : I×I => V k.1 k.2) p=0 := by
  let v : Option (I×I) → B := fun k => k.elim Vi.det (fun k => V k.1 k.2)
  let M : Matrix I I (MvPolynomial (Option (I×I)) K) := fun i j => MvPolynomial.X (some (i,j))
  have hm : M.map (MvPolynomial.aeval v) = V := by
    ext i j
    change MvPolynomial.aeval v (MvPolynomial.X (some (i,j))) = V i j
    rw [MvPolynomial.aeval_X]
    rfl
  have hd : MvPolynomial.aeval v (M.det * MvPolynomial.X none - 1) = 0 := by
    rw [map_sub,map_mul,map_one,MvPolynomial.aeval_X]
    change MvPolynomial.aeval v M.det * Vi.det - 1 = 0
    have hdet : MvPolynomial.aeval v M.det = V.det :=
      (RingHom.map_det (MvPolynomial.aeval (R:=K) v).toRingHom M).trans (congrArg Matrix.det hm)
    rw [hdet,← Matrix.det_mul,hV,Matrix.det_one,sub_self]
  have he (x : Option (I×I) → K)
      (hx : ∀ q : MvPolynomial (Option (I×I)) K,
        MvPolynomial.aeval v q=0 → MvPolynomial.aeval x q=0) :
      MvPolynomial.aeval x (MvPolynomial.rename some p) = 0 := by
    let P : Matrix I I K := fun i j => x (some (i,j))
    have hM : M.map (MvPolynomial.aeval x) = P := by
      ext i j
      change MvPolynomial.aeval x (MvPolynomial.X (some (i,j))) = P i j
      exact MvPolynomial.aeval_X ..
    have hu := hx _ hd
    rw [map_sub,map_mul,map_one,MvPolynomial.aeval_X,sub_eq_zero] at hu
    have hdP : MvPolynomial.aeval x M.det = P.det :=
      (RingHom.map_det (MvPolynomial.aeval (R:=K) x).toRingHom M).trans (congrArg Matrix.det hM)
    rw [hdP] at hu
    have hUnit : IsUnit P := by
      rw [Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr (by intro h; rw [h,zero_mul] at hu; exact zero_ne_one hu)
    rw [MvPolynomial.aeval_rename]
    change MvPolynomial.eval (fun k : I×I => P k.1 k.2) p = 0
    apply hp P hUnit
    intro q hq
    have hh := hx (MvPolynomial.rename some q) (by
      rw [MvPolynomial.aeval_rename]
      exact hq)
    rw [MvPolynomial.aeval_rename] at hh
    exact hh
  have hh := reducedPolynomialRelations_pointwise v (MvPolynomial.rename some p) he
  rw [MvPolynomial.aeval_rename] at hh
  exact hh

#print axioms matrix_reduced_invertible_points_vanishing
end Vienna08
