module
public import Vienna08.LowRankSchmidtDecomposition

@[expose] public section
open Matrix Set
open scoped ComplexOrder Kronecker

namespace Vienna08
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

theorem lowRank_rankOne_psd_exists_pure {ρ : Operator} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hr : ρ.rank = 1) :
    ∃ ψ : Basis → ℂ, ρ = Matrix.vecMulVec ψ (star ψ) := by
  let s := hρ.isHermitian.eigenvalues
  let U := hρ.isHermitian.eigenvectorUnitary
  let D : Operator := diagonal fun i => (s i : ℂ)
  have hs : Fintype.card {i // s i ≠ 0} = 1 :=
    hρ.isHermitian.rank_eq_card_non_zero_eigs.symm.trans hr
  obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp hs
  let p := j.val
  have hz (i : Basis) (hi : i ≠ p) : s i = 0 := by
    by_contra! hh
    exact hi (congrArg Subtype.val (hj ⟨i,hh⟩))
  have hsum : ∑ i, s i = 1 := by
    have h := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [htr,Complex.one_re,Complex.re_sum] at h
    simpa [s] using h.symm
  have he : s p = 1 := by
    rw [Finset.sum_eq_single p (fun i _ hi => hz i hi) (by simp)] at hsum
    exact hsum
  let e : Basis → ℂ := Pi.single p 1
  have hD : D = Matrix.vecMulVec e (star e) := by
    ext i k
    rw [Matrix.vecMulVec_apply,Pi.star_apply]
    by_cases h : i = k
    · subst k
      by_cases hi : i = p
      · subst i
        simp [D,e,he,Matrix.diagonal_apply,Pi.single_apply]
      · simp [D,e,Matrix.diagonal_apply,Pi.single_apply,hi,hz i hi]
    · rw [show D i k = 0 from Matrix.diagonal_apply_ne _ h]
      by_cases hi : i = p
      · have hk : k ≠ p := fun hp => h (hi.trans hp.symm)
        simp [e,Pi.single_apply,hk]
      · simp [e,Pi.single_apply,hi]
  refine ⟨(U : Operator) *ᵥ e,?_⟩
  have hh : lowRankUnitaryConj U D = ρ := hρ.isHermitian.spectral_theorem.symm
  rw [hD,lowRank_unitary_conj_pure] at hh
  exact hh.symm

theorem lowRank_pure_singular_isPPT (ψ : Basis → ℂ)
    (htr : (Matrix.vecMulVec ψ (star ψ)).trace = 1)
    (hSing : ¬IsUnit (lowRankCoefficientMatrix ψ)) :
    isPPT (Matrix.vecMulVec ψ (star ψ)) := by
  let X := lowRankCoefficientMatrix ψ
  have hdet : X.det = 0 := by
    by_contra! hne
    exact hSing ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  have Xnz : X ≠ 0 := by
    intro he
    have hef : ψ = 0 := by
      funext ⟨i,j⟩
      exact congrArg (fun M : LowRankCoefficientMatrix => M i j) he
    simp [hef] at htr
  have hp : ∃ (i j : Qubit), X i j ≠ 0 := by
    by_contra! hn
    exact Xnz (by ext i j; exact hn i j)
  obtain ⟨i₀,j₀,h₀⟩ := hp
  have hminor (i j k l : Qubit) : X i j * X k l = X i l * X k j := by
    have he := hdet
    rw [Matrix.det_fin_two] at he
    have hreversed : X 1 1 * X 0 0 = X 1 0 * X 0 1 :=
      (mul_comm _ _).trans ((sub_eq_zero.mp he).trans (mul_comm _ _))
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first
      | exact hreversed
      | exact hreversed.symm
      | exact sub_eq_zero.mp he
      | exact (sub_eq_zero.mp he).symm
      | simpa only [mul_comm] using sub_eq_zero.mp he
      | simpa only [mul_comm] using (sub_eq_zero.mp he).symm
      | ring
  let u : Qubit → ℂ := fun i => X i j₀
  let v : Qubit → ℂ := fun j => X i₀ j / X i₀ j₀
  have he (i j : Qubit) : ψ (i,j) = u i * v j := by
    change X i j = X i j₀ * (X i₀ j / X i₀ j₀)
    rw [← mul_div_assoc]
    exact (eq_div_iff h₀).mpr (hminor i j i₀ j₀)
  let η : Basis → ℂ := fun i => u i.1 * star (v i.2)
  have hf : partialTranspose (Matrix.vecMulVec ψ (star ψ)) =
      Matrix.vecMulVec η (star η) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [partialTranspose,Matrix.vecMulVec_apply,Pi.star_apply,η,he,star_mul,star_star]
    ring
  refine ⟨⟨positiveSemidefinite_iff_matrix.mpr (Matrix.posSemidef_vecMulVec_self_star ψ), htr⟩,?_⟩
  rw [hf]
  exact positiveSemidefinite_iff_matrix.mpr (Matrix.posSemidef_vecMulVec_self_star η)

theorem lowRank_rankOne_NPT_schmidt {ρ : Operator} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hr : ρ.rank = 1) (hn : ¬isPPT ρ) :
    ∃ (U V : LowRankQubitUnitary) (a b : ℝ), 0<a ∧ 0<b ∧ a+b=1 ∧
      ρ = lowRankUnitaryConj (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure a b) := by
  obtain ⟨ψ, hψ⟩ := lowRank_rankOne_psd_exists_pure hρ htr hr
  rw [hψ] at htr
  have hX : IsUnit (lowRankCoefficientMatrix ψ) := by
    by_contra! h
    exact hn (hψ.symm ▸ lowRank_pure_singular_isPPT ψ htr h)
  rw [hψ]
  exact lowRank_pure_schmidt_of_invertible ψ htr hX

theorem lowRank_rankOne_NPT_nonBell_reconstruction {ρ : Operator} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hr : ρ.rank = 1) (hn : ¬isPPT ρ)
    (hBell : ∀ U V : LowRankQubitUnitary,
      ρ ≠ lowRankUnitaryConj (lowRankLocalTensorUnitary U V) (lowRankSchmidtPure (1/2) (1/2))) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy ρ) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight ρ x i) /
        ((MeasureTheory.volume : MeasureTheory.Measure Coord) initialTiltBall).toReal = pauliCoordinates A i := by
  obtain ⟨U,V,a,b,ha,hb,hab,h⟩ := lowRank_rankOne_NPT_schmidt hρ htr hr hn
  have hab' : a ≠ b := by
    intro he
    have e₁ : a = 1/2 := by linarith only [he,hab]
    have e₂ : b = 1/2 := by linarith only [he,hab]
    exact hBell U V (by simpa only [e₁,e₂] using h)
  rw [h]
  exact manuscriptWeight_separable_reconstruction_of_localUnequalSchmidt U V ha hb hab hab'

#print axioms lowRank_rankOne_NPT_schmidt
#print axioms lowRank_rankOne_NPT_nonBell_reconstruction
end Vienna08
