module
public import Vienna08.RepeatedStationarity
public import Mathlib.RingTheory.Algebraic.Basic

@[expose] public section
open Polynomial
namespace Vienna08
set_option maxHeartbeats 850000

variable {K : Type*} [Field K]

noncomputable def repeatedBQ (p v : K) : K[X] :=
  C (1+p-v)*X^2+C (1-v)*X-C p

noncomputable def repeatedBL (p v u B : K) : K[X] :=
  (1+X)*(C ((1+p)*B*v)*X - C u*(X-C p))

noncomputable def repeatedBM (p v u B : K) : K[X] :=
  (X-C p)*repeatedBQ p v - C ((1+p)*B*u)*X^2*(1+X)

noncomputable def repeatedBElimination (p v u B : K) : K[X] :=
  C (1+p)*(repeatedBM p v u B)^2 +
    C u*(1+X)*repeatedBM p v u B*repeatedBL p v u B +
    repeatedBQ p v*(repeatedBL p v u B)^2

theorem repeatedBElimination_eval_zero (p v u B : K) :
    (repeatedBElimination p v u B).eval 0 = (1+p)*p^4 := by
  simp [repeatedBElimination,repeatedBM,repeatedBL,repeatedBQ]
  ring

/-- The stationary conic and the rational envelope formula (6) imply
that x is algebraic over any field containing the input parameter and B.
The elimination polynomial has a nonzero constant term, and the proof
does not assume its linear elimination coefficient is nonzero at x. -/
theorem repeatedB_algebraic_x {E : Type*} [Field E] [Algebra K E]
    {p v u B : K} (hp : p ≠ 0) (hp1 : 1+p ≠ 0) {x s : E}
    (hconic :
      (1+algebraMap K E p)*s^2 - algebraMap K E u*(1+x)*s +
        (1+algebraMap K E p-algebraMap K E v)*x^2+(1-algebraMap K E v)*x-algebraMap K E p=0)
    (hB :
      algebraMap K E B*x*(1+x)*(algebraMap K E v*s-algebraMap K E u*x) =
        s^2*(x-algebraMap K E p)) :
    IsAlgebraic K x := by
  let Q := (aeval x) (repeatedBQ p v)
  let L := (aeval x) (repeatedBL p v u B)
  let M := (aeval x) (repeatedBM p v u B)
  have q : Q = (1+algebraMap K E p-algebraMap K E v)*x^2+
      (1-algebraMap K E v)*x-algebraMap K E p := by
    simp [Q,repeatedBQ]
  have l : L = (1+x)*((1+algebraMap K E p)*algebraMap K E B*algebraMap K E v*x -
      algebraMap K E u*(x-algebraMap K E p)) := by simp [L,repeatedBL]
  have m : M = (x-algebraMap K E p)*Q-(1+algebraMap K E p)*algebraMap K E B*
      algebraMap K E u*x^2*(1+x) := by simp [M,repeatedBM,Q]
  have hC : (1+algebraMap K E p)*s^2 - algebraMap K E u*(1+x)*s+Q=0 := by
    rw [q]
    linear_combination hconic
  have hLM : L*s+M=0 := by
    rw [l,m]
    linear_combination (x-algebraMap K E p)*hC + (1+algebraMap K E p)*hB
  have hLM' : M = -(L*s) := by linear_combination hLM
  refine ⟨repeatedBElimination p v u B,?_,?_⟩
  · intro hzero
    have h := repeatedBElimination_eval_zero p v u B
    rw [hzero,eval_zero] at h
    exact (mul_ne_zero hp1 (pow_ne_zero _ hp)) h.symm
  · change (aeval x) (repeatedBElimination p v u B) = 0

    simp only [repeatedBElimination, map_add,map_mul,map_pow,aeval_C,map_one,aeval_X]
    change (1+algebraMap K E p)*M^2 + algebraMap K E u*(1+x)*M*L + Q*L^2 = 0
    rw [hLM']
    linear_combination L^2*hC


theorem repeatedConic_algebraic_s {E : Type*} [Field E] [Algebra K E]
    {p v u : K} (hp1 : 1+p ≠ 0) {x s : E} (hx : IsAlgebraic K x)
    (hconic :
      (1+algebraMap K E p)*s^2 - algebraMap K E u*(1+x)*s +
        (1+algebraMap K E p-algebraMap K E v)*x^2+(1-algebraMap K E v)*x-algebraMap K E p=0) :
    IsAlgebraic K s := by
  let L := Subalgebra.algebraicClosure K E
  let xL : L := ⟨x,hx⟩
  have memC : ∀ a : K, algebraMap K E a ∈ L := fun a => L.algebraMap_mem a
  let pL : L := ⟨algebraMap K E p,memC p⟩
  let vL : L := ⟨algebraMap K E v,memC v⟩
  let uL : L := ⟨algebraMap K E u,memC u⟩
  let T : L[X] := C (1+pL)*X^2 - C (uL*(1+xL))*X +
      C ((1+pL-vL)*xL^2+(1-vL)*xL-pL)
  have hLead : T.coeff 2 = 1+pL := by
    classical
    simp only [T,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
    norm_num
  have hT0 : T ≠ 0 := by
    intro hh
    rw [hh,coeff_zero] at hLead
    have h' := congrArg ((↑) : L → E) hLead
    change 0 = 1+algebraMap K E p at h'
    have he : algebraMap K E (1+p) = 0 := by simpa using h'.symm
    exact hp1 ((algebraMap K E).injective (by simpa using he))
  have hTs : (aeval s) T = 0 := by
    simp only [T,map_add,map_mul,map_sub,map_pow,aeval_C,aeval_X]
    change (1+algebraMap K E p)*s^2 - (algebraMap K E u*(1+x))*s +
        ((1+algebraMap K E p-algebraMap K E v)*x^2+(1-algebraMap K E v)*x-algebraMap K E p)=0
    linear_combination hconic
  exact (show IsAlgebraic L s from ⟨T,hT0,hTs⟩).restrictScalars K

theorem repeatedBZ_algebraic_radius {E : Type*} [Field E] [Algebra K E]
    {x s r : E} (hx : IsAlgebraic K x) (hs : IsAlgebraic K s) (hr : r^2=x^2+s^2) :
    IsAlgebraic K r := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [hr]
  exact (hx.pow 2).add (hs.pow 2)

end Vienna08
