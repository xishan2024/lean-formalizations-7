module

public import Vienna08.EntropyUnitarySymmetry
public import Vienna08.FamilyPositive
public import Mathlib.Tactic.FinCases

@[expose] public section

open Matrix Set
open scoped ComplexOrder

namespace Vienna08
set_option maxHeartbeats 900000

noncomputable def tensorPhaseUnitary (a b : Qubit → ℂ)
    (ha : ∀ i, a i * star (a i) = 1) (hb : ∀ i, b i * star (b i) = 1) :
    unitary Operator := by
  let z : Basis → ℂ := fun i => a i.1*b i.2
  have hz (i : Basis) : z i * star (z i) = 1 := by
    dsimp only [z]
    rw [star_mul]
    calc
      _ = (a i.1 * star (a i.1)) * (b i.2 * star (b i.2)) := by ring
      _ = 1 := by rw [ha,hb,one_mul]
  refine ⟨diagonal z, Unitary.mem_iff.mpr ⟨?_,?_⟩⟩
  · change (diagonal z)ᴴ * diagonal z = _
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact (mul_comm _ _).trans (hz i)
  · change diagonal z * (diagonal z)ᴴ = _
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact hz i

theorem tensorPhase_conj_entry (a b : Qubit → ℂ)
    (ha : ∀ i, a i * star (a i) = 1) (hb : ∀ i, b i * star (b i) = 1)
    (A : Operator) (i j : Basis) :
    Unitary.conjStarAlgAut ℂ Operator (tensorPhaseUnitary a b ha hb) A i j =
      (a i.1*b i.2)*A i j*star (a j.1*b j.2) := by
  rw [Unitary.conjStarAlgAut_apply]
  let z : Basis → ℂ := fun k => a k.1*b k.2
  change (diagonal z * A * (diagonal z)ᴴ) i j = _
  rw [diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

theorem tensorPhase_partialTranspose (a b : Qubit → ℂ)
    (ha : ∀ i, a i * star (a i) = 1) (hb : ∀ i, b i * star (b i) = 1)
    (hb' : ∀ i, star (b i) * star (star (b i)) = 1) (A : Operator) :
    partialTranspose (Unitary.conjStarAlgAut ℂ Operator (tensorPhaseUnitary a b ha hb) A) =
      Unitary.conjStarAlgAut ℂ Operator (tensorPhaseUnitary a (fun i => star (b i)) ha hb')
        (partialTranspose A) := by
  ext i j
  rw [show partialTranspose (Unitary.conjStarAlgAut ℂ Operator (tensorPhaseUnitary a b ha hb) A)
        i j = (Unitary.conjStarAlgAut ℂ Operator (tensorPhaseUnitary a b ha hb) A)
          (i.1,j.2) (j.1,i.2) from rfl, tensorPhase_conj_entry, tensorPhase_conj_entry]
  simp only [partialTranspose,star_mul,star_star]
  ring

theorem tensorPhase_preserves_PPT (a b : Qubit → ℂ)
    (ha : ∀ i, a i * star (a i) = 1) (hb : ∀ i, b i * star (b i) = 1)
    {A : Operator} (hA : isPPT A) :
    isPPT (Unitary.conjStarAlgAut ℂ Operator (tensorPhaseUnitary a b ha hb) A) := by
  let U := tensorPhaseUnitary a b ha hb
  have hb' (i) : star (b i) * star (star (b i)) = 1 := by
    rw [star_star,mul_comm,hb]
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply positiveSemidefinite_iff_matrix.mpr
    rw [Unitary.conjStarAlgAut_apply]
    exact (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff.2
      (positiveSemidefinite_iff_matrix.mp hA.1.1)
  · exact (trace_unitary_conj U A).trans hA.1.2
  · apply positiveSemidefinite_iff_matrix.mpr
    rw [tensorPhase_partialTranspose a b ha hb hb' A, Unitary.conjStarAlgAut_apply]
    exact (Unitary.isUnit_coe (U := tensorPhaseUnitary a (fun i => star (b i)) ha hb')).posSemidef_star_right_conjugate_iff.2
      (positiveSemidefinite_iff_matrix.mp hA.2)

noncomputable def quarterPhase (i : Qubit) : ℂ := if i=0 then 1 else Complex.I

theorem quarterPhase_unit (i : Qubit) : quarterPhase i * star (quarterPhase i) = 1 := by
  fin_cases i <;> simp [quarterPhase,Complex.star_def,Complex.conj_I,Complex.I_mul_I]

theorem quarterPhase_inv_unit (i : Qubit) :
    star (quarterPhase i) * star (star (quarterPhase i)) = 1 := by
  rw [star_star,mul_comm,quarterPhase_unit]

noncomputable def oppositeQuarterPhase : unitary Operator :=
  tensorPhaseUnitary quarterPhase (fun i => star (quarterPhase i)) quarterPhase_unit quarterPhase_inv_unit

theorem rho_fixed_oppositeQuarterPhase (p δ v u : ℝ) :
    Unitary.conjStarAlgAut ℂ Operator oppositeQuarterPhase (rho p δ v u) = rho p δ v u := by
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  change Unitary.conjStarAlgAut ℂ Operator (tensorPhaseUnitary quarterPhase
    (fun i => star (quarterPhase i)) quarterPhase_unit quarterPhase_inv_unit) _
      (i₁,i₂) (j₁,j₂) = _
  rw [tensorPhase_conj_entry]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [rho,quarterPhase,Complex.star_def,Complex.conj_I,Complex.I_mul_I] <;> ring_nf <;> simp [pow_two,Complex.I_mul_I] <;> ring

/-- The actual full-rank optimizer, not merely a stationary candidate, is
fixed by a nontrivial opposite local phase. -/
theorem rho_optimum_fixed_oppositeQuarterPhase {p δ v u : ℝ}
    (hρ : (rho p δ v u).PosDef) {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (rho p δ v u)) pptPauliDomain q) :
    Unitary.conjStarAlgAut ℂ Operator oppositeQuarterPhase (affineState pauliBasis q) =
      affineState pauliBasis q :=
  entropy_optimum_fixed_unitary hρ _ (rho_fixed_oppositeQuarterPhase p δ v u)
    (fun h => tensorPhase_preserves_PPT quarterPhase (fun i => star (quarterPhase i))
      quarterPhase_unit quarterPhase_inv_unit h) hq hmin

theorem tensorPhase_fixed_entry_zero (a b : Qubit → ℂ)
    (ha : ∀ i, a i * star (a i) = 1) (hb : ∀ i, b i * star (b i) = 1)
    {A : Operator}
    (hA : Unitary.conjStarAlgAut ℂ Operator (tensorPhaseUnitary a b ha hb) A = A)
    {i j : Basis} (hij : a i.1*b i.2 ≠ a j.1*b j.2) : A i j = 0 := by
  let z := fun k : Basis => a k.1*b k.2
  have he := congrArg (fun X : Operator => X i j) hA
  rw [tensorPhase_conj_entry] at he
  change z i*A i j*star (z j) = A i j at he
  by_contra hn
  have hmul : (z i*star (z j)-1)*A i j = 0 := by linear_combination he
  have hz : z i*star (z j) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hn)
  have hh : star (z j)*z j = 1 := by
    dsimp only [z]
    rw [star_mul]
    calc
      _ = (a j.1*star (a j.1))*(b j.2*star (b j.2)) := by ring
      _ = 1 := by rw [ha,hb,one_mul]
  apply hij
  change z i = z j
  calc
    _ = z i * (star (z j)*z j) := by rw [hh,mul_one]
    _ = (z i*star (z j))*z j := (mul_assoc (z i) (star (z j)) (z j)).symm
    _ = _ := by rw [hz,one_mul]

theorem rho_optimum_phase_separated_entry_zero {p δ v u : ℝ}
    (hρ : (rho p δ v u).PosDef) {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (rho p δ v u)) pptPauliDomain q)
    {i j : Basis} (h :
      quarterPhase i.1*star (quarterPhase i.2) ≠ quarterPhase j.1*star (quarterPhase j.2)) :
    affineState pauliBasis q i j = 0 :=
  tensorPhase_fixed_entry_zero quarterPhase (fun i => star (quarterPhase i))
    quarterPhase_unit quarterPhase_inv_unit (rho_optimum_fixed_oppositeQuarterPhase hρ hq hmin) h

theorem quarterPhase_labeled_entries_separated (i j : Basis)
    (hij : i ≠ j)
    (hc : ¬ ((i = (0,0) ∧ j = (1,1)) ∨ (i = (1,1) ∧ j = (0,0)))) :
    quarterPhase i.1*star (quarterPhase i.2) ≠ quarterPhase j.1*star (quarterPhase j.2) := by
  rcases i with ⟨i₁,i₂⟩
  rcases j with ⟨j₁,j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp_all [quarterPhase,Complex.conj_I,Complex.I_mul_I]
  all_goals
    intro he
    have h := congrArg Complex.im he
    norm_num [Complex.mul_im] at h

/-- Off-diagonal entries of the actual optimizer vanish outside the one
corner pair, for the repeated and the simple-spectrum input families alike. -/
theorem rho_optimum_only_corner_off_diagonal {p δ v u : ℝ}
    (hρ : (rho p δ v u).PosDef) {q : Coord} (hq : q ∈ pptPauliDomain)
    (hmin : IsMinOn (extendedEntropyObjective (rho p δ v u)) pptPauliDomain q)
    {i j : Basis} (hij : i ≠ j)
    (hc : ¬ ((i = (0,0) ∧ j = (1,1)) ∨ (i = (1,1) ∧ j = (0,0)))) :
    affineState pauliBasis q i j = 0 :=
  rho_optimum_phase_separated_entry_zero hρ hq hmin (quarterPhase_labeled_entries_separated i j hij hc)

end Vienna08
