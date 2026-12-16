module
public import Vienna08.LowRankBellActualSchur
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
open Matrix Set
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

variable {X ι κ μ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {n : WithTop ℕ∞}

theorem lowRank_contDiffAt_matrixDet [Fintype ι] [DecidableEq ι]
    {A : X → Matrix ι ι ℂ} (hA : ∀ i j, ContDiffAt ℝ n (fun z => A z i j) x) :
    ContDiffAt ℝ n (fun z => (A z).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  have hh (s : Finset ι) : ContDiffAt ℝ n (fun z => ∏ i ∈ s, A z (σ i) i) x := by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffAt_const : ContDiffAt ℝ n (fun _ : X => (1:ℂ)) x)
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hA _ _).mul ih
  exact contDiffAt_const.mul (hh Finset.univ)

theorem lowRank_contDiffAt_matrixInv_entry [Fintype ι] [DecidableEq ι]
    {A : X → Matrix ι ι ℂ} (hA : ∀ i j, ContDiffAt ℝ n (fun z => A z i j) x)
    (hD : (A x).det ≠ 0) (i j : ι) :
    ContDiffAt ℝ n (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  apply ContDiffAt.mul
  · exact (contDiffAt_inv ℝ hD).comp x (lowRank_contDiffAt_matrixDet hA)
  · apply lowRank_contDiffAt_matrixDet
    intro p q
    by_cases hp : p=j
    · subst p
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simpa only [Matrix.updateRow_ne hp] using hA p q

theorem lowRank_contDiffAt_matrixMul_entry [Fintype κ]
    {A : X → Matrix ι κ ℂ} {B : X → Matrix κ μ ℂ}
    (hA : ∀ i k, ContDiffAt ℝ n (fun z => A z i k) x)
    (hB : ∀ k j, ContDiffAt ℝ n (fun z => B z k j) x) (i : ι) (j : μ) :
    ContDiffAt ℝ n (fun z => (A z * B z) i j) x := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum (fun k _ => (hA i k).mul (hB k j))

theorem lowRank_contDiffAt_affineState_entry {q : X → Coord} (hq : ∀ k, ContDiffAt ℝ n (fun z => q z k) x)
    (i j : Basis) : ContDiffAt ℝ n (fun z => affineState pauliBasis (q z) i j) x := by
  simp only [affineState]
  apply ContDiffAt.add contDiffAt_const
  exact ContDiffAt.sum (fun k _ => (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hq k)).mul
    contDiffAt_const)

theorem lowRank_contDiffAt_chartDirection_entry {q : X → Coord}
    (hq : ∀ k, ContDiffAt ℝ n (fun z => q z k) x) (i j : Basis) :
    ContDiffAt ℝ n (fun z => chartDirection pauliBasis (q z) i j) x := by
  simp only [chartDirection]
  exact ContDiffAt.sum (fun k _ => (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hq k)).mul
    contDiffAt_const)

theorem lowRank_contDiffAt_bellBlock_entry {A : X → Operator}
    (hA : ∀ i j, ContDiffAt ℝ n (fun z => A z i j) x) (i j : LowRankBellIndex) :
    ContDiffAt ℝ n (fun z => lowRankBellBlock (A z) i j) x := by
  let U := lowRankBellChange
  have hU : ∀ i j : Basis, ContDiffAt ℝ n (fun _ : X => U i j) x := fun _ _ => contDiffAt_const
  have hU' : ∀ i j : Basis, ContDiffAt ℝ n (fun _ : X => Uᴴ i j) x := fun _ _ => contDiffAt_const
  have hL : ∀ i j : Basis, ContDiffAt ℝ n (fun z => (Uᴴ * A z) i j) x :=
    lowRank_contDiffAt_matrixMul_entry hU' hA
  change ContDiffAt ℝ n (fun z => (Uᴴ*A z*U) (lowRankBellBasisIndex i) (lowRankBellBasisIndex j)) x
  exact lowRank_contDiffAt_matrixMul_entry hL hU _ _

#print axioms lowRank_contDiffAt_matrixInv_entry
end Vienna08
