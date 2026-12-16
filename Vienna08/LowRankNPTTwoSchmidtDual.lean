module
public import Vienna08.LowRankSchmidtDecomposition
public import Vienna08.LowRankRankOneReduction
@[expose] public section
open Matrix Set
open scoped ComplexOrder
namespace Vienna08
set_option maxRecDepth 4500
set_option maxHeartbeats 700000

def lowRankNPTTwo_schmidtDiagonalizer : Operator :=
  fun i j =>
    if i = (0,0) ∧ j = (0,0) then 1 else
    if i = (1,1) ∧ j = (1,1) then 1 else
    if i = (0,1) ∧ j = (0,1) then 1 else
    if i = (0,1) ∧ j = (1,0) then 1 else
    if i = (1,0) ∧ j = (0,1) then 1 else
    if i = (1,0) ∧ j = (1,0) then -1 else 0

def lowRankNPTTwo_diagWeight (i : Basis) : ℂ :=
  if i = (0,0) ∨ i = (1,1) then 1 else 2

noncomputable def lowRankNPTTwo_schmidtShiftDiag (a b α β : ℝ) (i : Basis) : ℝ :=
  if i = (0,0) then α-β*a else if i = (1,1) then α-β*b else
    if i = (0,1) then 2*(α-β*(Real.sqrt a*Real.sqrt b)) else
      2*(α+β*(Real.sqrt a*Real.sqrt b))

theorem lowRankNPTTwo_schmidtDiagonalizer_hermitian :
    lowRankNPTTwo_schmidtDiagonalizer.IsHermitian := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [lowRankNPTTwo_schmidtDiagonalizer]

theorem lowRankNPTTwo_schmidtDiagonalizer_isUnit : IsUnit lowRankNPTTwo_schmidtDiagonalizer := by
  let T := lowRankNPTTwo_schmidtDiagonalizer
  let w := lowRankNPTTwo_diagWeight
  have hs : T*T = diagonal w := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [T,w,lowRankNPTTwo_schmidtDiagonalizer,lowRankNPTTwo_diagWeight,
        Matrix.mul_apply,Basis,Qubit,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.diagonal_apply]
  have hne (i : Basis) : w i ≠ 0 := by
    unfold w lowRankNPTTwo_diagWeight
    split_ifs <;> norm_num
  have hd : IsUnit (diagonal w) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hne i))
  exact isUnit_mul_self_iff.mp (hs.symm ▸ hd)

theorem lowRankNPTTwo_schmidt_shift_diagonalize {a b α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lowRankNPTTwo_schmidtDiagonalizerᴴ *
      ((α : ℂ) • 1 - (β : ℂ) • partialTranspose (lowRankSchmidtPure a b)) *
      lowRankNPTTwo_schmidtDiagonalizer =
    diagonal (fun i => (lowRankNPTTwo_schmidtShiftDiag a b α β i : ℂ)) := by
  rw [lowRankNPTTwo_schmidtDiagonalizer_hermitian.eq]
  have hsa : (Real.sqrt a : ℂ)*(Real.sqrt a : ℂ) = a := by
    exact_mod_cast Real.mul_self_sqrt ha
  have hsb : (Real.sqrt b : ℂ)*(Real.sqrt b : ℂ) = b := by
    exact_mod_cast Real.mul_self_sqrt hb
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [lowRankNPTTwo_schmidtDiagonalizer,Matrix.mul_apply,Basis,Qubit,
      Fintype.sum_prod_type,Fin.sum_univ_two, Matrix.diagonal_apply,Matrix.one_apply,
      partialTranspose,lowRankSchmidtPure,lowRankSchmidtVec,Matrix.vecMulVec_apply,
      Pi.star_apply,Complex.star_def,lowRankNPTTwo_schmidtShiftDiag,hsa,hsb] <;>
    push_cast <;> ring

#print axioms lowRankNPTTwo_schmidt_shift_diagonalize

theorem lowRankNPTTwo_rank_schmidt_shift {a b α β : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hK : ((α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose (lowRankSchmidtPure a b)).PosSemidef) :
    let K := (α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose (lowRankSchmidtPure a b)
    K.rank = 1 ∨ K.rank = 3 ∨ K.rank = 4 := by
  let K := (α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose (lowRankSchmidtPure a b)
  let T := lowRankNPTTwo_schmidtDiagonalizer
  let f := lowRankNPTTwo_schmidtShiftDiag a b α β
  let c := Real.sqrt a*Real.sqrt b
  have hd : Tᴴ*K*T = diagonal (fun i : Basis => (f i : ℂ)) :=
    lowRankNPTTwo_schmidt_shift_diagonalize ha.le hb
  have ht := lowRankNPTTwo_schmidtDiagonalizer_isUnit
  have htD : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp ht
  have htH : IsUnit Tᴴ.det := by rw [lowRankNPTTwo_schmidtDiagonalizer_hermitian.eq]; exact htD
  have hr : K.rank = Fintype.card {i : Basis // (f i : ℂ) ≠ 0} := by
    rw [← Matrix.rank_mul_eq_right_of_isUnit_det Tᴴ K htH,
      ← Matrix.rank_mul_eq_left_of_isUnit_det T (Tᴴ * K) htD,hd,Matrix.rank_diagonal]
  have hPSD : (diagonal fun i : Basis => (f i : ℂ)).PosSemidef :=
    hd ▸ hK.conjTranspose_mul_mul_same T
  have hdiag00 : 0 ≤ α-β*a := by
    have h := (Complex.nonneg_iff.mp (hPSD.diag_nonneg (i := (0,0)))).1
    simpa [f,lowRankNPTTwo_schmidtShiftDiag] using h
  have hc₀ : 0 ≤ c := by positivity
  have hc_le : c ≤ a := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg a)).trans_eq
    (Real.mul_self_sqrt ha.le)
  have hu : 0 < 2*(α+β*c) := by positivity
  have hf00 : f (0,0) = α-β*a := by norm_num [f,lowRankNPTTwo_schmidtShiftDiag]
  have hf11 : f (1,1) = α-β*b := by norm_num [f,lowRankNPTTwo_schmidtShiftDiag]
  have hf01 : f (0,1) = 2*(α-β*c) := by norm_num [f,c,lowRankNPTTwo_schmidtShiftDiag]
  have hf10 : f (1,0) = 2*(α+β*c) := by norm_num [f,c,lowRankNPTTwo_schmidtShiftDiag]
  change K.rank = 1 ∨ K.rank = 3 ∨ K.rank = 4
  rw [hr]
  rcases hdiag00.eq_or_lt with hh | hh
  · have hα' : α = β*a := by linarith
    rcases hba.eq_or_lt with hba' | hba'
    · left
      have hc' : c = a := by dsimp [c]; rw [hba']; exact Real.mul_self_sqrt ha.le
      have hf (i : Basis) : (f i : ℂ) ≠ 0 ↔ i = (1,0) := by
        rcases i with ⟨i,j⟩
        fin_cases i <;> fin_cases j <;>
          norm_num [Complex.ofReal_eq_zero,hf00,hf11,hf01,hf10,hh.symm,hba',hc',hu.ne']
        exact_mod_cast (show α+β*a ≠ 0 from (by positivity : 0 < α+β*a).ne')
      exact (Fintype.card_congr (Equiv.subtypeEquivRight hf)).trans (Fintype.card_subtype_eq _)
    · right; left
      have hc' : c < a := (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hb hba') (Real.sqrt_pos_of_pos ha)).trans_eq
        (Real.mul_self_sqrt ha.le)
      have h1 : 0 < α-β*b := by nlinarith only [hα',mul_lt_mul_of_pos_left hba' hβ]
      have h2 : 0 < 2*(α-β*c) := by nlinarith only [hα',mul_lt_mul_of_pos_left hc' hβ]
      have hf (i : Basis) : (f i : ℂ) ≠ 0 ↔ i ≠ (0,0) := by
        rcases i with ⟨i,j⟩
        fin_cases i <;> fin_cases j <;>
          norm_num [Complex.ofReal_eq_zero,hf00,hf11,hf01,hf10,hh.symm,h1.ne',h2.ne',hu.ne']
        · exact_mod_cast (show α-β*c ≠ 0 from (by linarith : 0 < α-β*c).ne')
        · exact_mod_cast (show α+β*c ≠ 0 from (by positivity : 0 < α+β*c).ne')
        · exact_mod_cast h1.ne'
      exact (Fintype.card_congr (Equiv.subtypeEquivRight hf)).trans (show Fintype.card {i : Basis // i ≠ (0,0)} = 3 by decide)
  · right; right
    have h1 : 0 < α-β*b := by nlinarith only [hh,mul_le_mul_of_nonneg_left hba hβ.le]
    have h2 : 0 < 2*(α-β*c) := by nlinarith only [hh,mul_le_mul_of_nonneg_left hc_le hβ.le]
    have hf (i : Basis) : (f i : ℂ) ≠ 0 ↔ True := by
      rcases i with ⟨i,j⟩
      fin_cases i <;> fin_cases j <;>
        norm_num [Complex.ofReal_eq_zero,hf00,hf11,hf01,hf10,hh.ne',h1.ne',h2.ne',hu.ne']
      · exact_mod_cast hh.ne'
      · exact_mod_cast (show α-β*c ≠ 0 from (by linarith : 0 < α-β*c).ne')
      · exact_mod_cast (show α+β*c ≠ 0 from (by positivity : 0 < α+β*c).ne')
      · exact_mod_cast h1.ne'
    exact (Fintype.card_congr (Equiv.subtypeEquivRight hf)).trans (by
      rw [Fintype.card_subtype_true]; decide)

#print axioms lowRankNPTTwo_rank_schmidt_shift


theorem lowRankNPTTwo_rank_schmidt_shift_unordered {a b α β : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) (hα : 0 < α) (hβ : 0 < β)
    (hK : ((α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose (lowRankSchmidtPure a b)).PosSemidef) :
    let K := (α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose (lowRankSchmidtPure a b)
    K.rank = 1 ∨ K.rank = 3 ∨ K.rank = 4 := by
  by_cases hoo : b ≤ a
  · exact lowRankNPTTwo_rank_schmidt_shift hb hoo (by linarith) hα hβ hK
  · have hlt : a < b := lt_of_not_ge hoo
    let K := (α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose (lowRankSchmidtPure a b)
    let K' := (α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose (lowRankSchmidtPure b a)
    let T := lowRankNPTTwo_schmidtDiagonalizer
    let f := lowRankNPTTwo_schmidtShiftDiag a b α β
    let f' := lowRankNPTTwo_schmidtShiftDiag b a α β
    let e := Equiv.swap ((0,0) : Basis) (1,1)
    have hf (i : Basis) : f' i = f (e i) := by
      rcases i with ⟨i,j⟩
      fin_cases i <;> fin_cases j <;>
        norm_num [f,f',e,Equiv.swap_apply_def,lowRankNPTTwo_schmidtShiftDiag, mul_comm (Real.sqrt b)]
    have hd : Tᴴ*K*T = diagonal (fun i : Basis => (f i : ℂ)) :=
      lowRankNPTTwo_schmidt_shift_diagonalize ha hb
    have hd' : Tᴴ*K'*T = diagonal (fun i : Basis => (f' i : ℂ)) :=
      lowRankNPTTwo_schmidt_shift_diagonalize hb ha
    have hp : (diagonal (fun i : Basis => (f i : ℂ))).PosSemidef :=
      hd ▸ hK.conjTranspose_mul_mul_same T
    have hp' : (diagonal (fun i : Basis => (f' i : ℂ))).PosSemidef := by
      refine Matrix.posSemidef_diagonal_iff.mpr fun i => ?_
      rw [hf]
      exact Matrix.posSemidef_diagonal_iff.mp hp (e i)
    have ht := lowRankNPTTwo_schmidtDiagonalizer_isUnit
    have htD : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp ht
    have htH : IsUnit Tᴴ.det := by rw [lowRankNPTTwo_schmidtDiagonalizer_hermitian.eq]; exact htD
    have hdInv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv _ htD
    have hK' : K'.PosSemidef := by
      have h := hp'.conjTranspose_mul_mul_same T⁻¹
      have he : T⁻¹ᴴ*(Tᴴ*K'*T)*T⁻¹ = (T*T⁻¹)ᴴ*K'*(T*T⁻¹) := by
        rw [Matrix.conjTranspose_mul]
        noncomm_ring
      rw [← hd',he,hdInv,Matrix.conjTranspose_one,one_mul,mul_one] at h
      exact h
    have hrank (A : Operator) (g : Basis → ℝ)
        (h : Tᴴ*A*T = diagonal (fun i : Basis => (g i : ℂ))) :
        A.rank = Fintype.card {i : Basis // (g i : ℂ) ≠ 0} := by
      rw [← Matrix.rank_mul_eq_right_of_isUnit_det Tᴴ A htH,
        ← Matrix.rank_mul_eq_left_of_isUnit_det T (Tᴴ*A) htD,h,Matrix.rank_diagonal]
    have hreq : K.rank = K'.rank := by
      rw [hrank K f hd,hrank K' f' hd']
      exact (Fintype.card_congr (Equiv.subtypeEquiv e fun i => by rw [hf])).symm
    have HH := lowRankNPTTwo_rank_schmidt_shift ha hlt.le (by linarith) hα hβ hK'
    change K.rank = 1 ∨ K.rank = 3 ∨ K.rank = 4
    rw [hreq]
    exact HH

theorem lowRankNPTTwo_shifted_schmidt_local_rank
    {a b α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) (hα : 0 < α) (hβ : 0 < β)
    {N : Operator} {U V : LowRankQubitUnitary}
    (hN : N = lowRankUnitaryConj (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure a b))
    (hK : ((α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose N).PosSemidef) :
    let K := (α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose N
    K.rank = 1 ∨ K.rank = 3 ∨ K.rank = 4 := by
  let K := (α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose N
  let K' := (α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose (lowRankSchmidtPure a b)
  let T := lowRankLocalTensorUnitary U (Matrix.UnitaryGroup.map_star V)
  let F := lowRankUnitaryConj T
  have hk : F K' = K := by
    simp only [F,K,K',hN,map_sub,map_smul,map_one,lowRank_local_conj_partialTranspose,T]
  have hi : F.symm K = K' := hk ▸ F.symm_apply_apply K'
  have hK' : K'.PosSemidef := by
    rw [← hi]
    change ((lowRankUnitaryConj T).symm K).PosSemidef
    rw [lowRankUnitaryConj,Unitary.conjStarAlgAut_symm,Unitary.conjStarAlgAut_apply]
    simpa only [Unitary.coe_star,star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose] using
      hK.conjTranspose_mul_mul_same (T : Operator)
  have hRank : K.rank = K'.rank := by
    rw [← hk]
    unfold F lowRankUnitaryConj
    rw [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose]
    have hU := (Matrix.isUnit_iff_isUnit_det _).mp (Unitary.isUnit_coe (U := T))
    have hU' : IsUnit ((T : Operator)ᴴ).det := by
      rw [← star_eq_conjTranspose, ← Unitary.coe_star]
      exact (Matrix.isUnit_iff_isUnit_det _).mp (Unitary.isUnit_coe (U := star T))
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU',Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU]
  change K.rank = 1 ∨ K.rank = 3 ∨ K.rank = 4
  rw [hRank]
  exact lowRankNPTTwo_rank_schmidt_shift_unordered ha hb hab hα hβ hK'

theorem lowRankNPTTwo_schmidt_dual_requires_nonzero_slack
    {a b α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) (hα : 0 < α) (hβ : 0 < β)
    {N G C : Operator} {U V : LowRankQubitUnitary}
    (hN : N = lowRankUnitaryConj (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure a b))
    (hG : G.PosSemidef) (hG₂ : G.rank = 2)
    (hDual : G + C = (α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose N) :
    C ≠ 0 := by
  intro he
  rw [he,add_zero] at hDual
  have hh := lowRankNPTTwo_shifted_schmidt_local_rank ha hb hab hα hβ hN (hDual ▸ hG)
  rw [← hDual] at hh
  change G.rank = 1 ∨ G.rank = 3 ∨ G.rank = 4 at hh
  rw [hG₂] at hh
  omega
#print axioms lowRankNPTTwo_schmidt_dual_requires_nonzero_slack

end Vienna08
