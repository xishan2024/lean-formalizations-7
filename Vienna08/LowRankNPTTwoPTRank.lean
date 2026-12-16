module
public import Vienna08.LowRankRankOneReduction
public import Vienna08.LowRankNPTTwoSchmidtDual
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
open Matrix Set
open scoped ComplexOrder Kronecker
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 800000

theorem lowRankNPTTwo_psd_zero_row_col {A : Operator} (hA : A.PosSemidef)
    {i : Basis} (hz : A i i = 0) : ∀ j, A j i = 0 ∧ A i j = 0 := by
  let e : Basis → ℂ := Pi.single i 1
  have hAe : A *ᵥ e = 0 := by
    apply (hA.dotProduct_mulVec_zero_iff (x := e)).mp
    simpa [e, Matrix.mulVec_single_one, Matrix.col_apply,Pi.star_apply, dotProduct,Pi.single_apply]
  intro j
  have hj : A j i = 0 := by
    simpa only [e,Matrix.mulVec_single_one,Matrix.col_apply, Pi.zero_apply] using congrFun hAe j
  have he := congrFun (congrFun hA.isHermitian.eq i) j
  simp only [Matrix.conjTranspose_apply, hj,star_zero] at he
  exact ⟨hj,he.symm⟩

theorem lowRankNPTTwo_pt_rank_zero_product_basis {A : Operator} (hA : A.PosSemidef)
    (hT : (partialTranspose A).PosSemidef) (hz : A (0,0) (0,0) = 0) :
    (partialTranspose A).rank = A.rank := by
  have h₁ := lowRankNPTTwo_psd_zero_row_col hA hz
  have h₂ := lowRankNPTTwo_psd_zero_row_col hT
    (show partialTranspose A (0,0) (0,0) = 0 from hz)
  have h13 : A (0,1) (1,0) = 0 := (h₂ (1,1)).2
  have h31 : A (1,0) (0,1) = 0 := (h₂ (1,1)).1
  let z := A (1,0) (1,1)
  let r := if z = 0 then (1:ℂ) else star z/z
  have hr : r ≠ 0 := by
    dsimp [r]; split_ifs with h
    · exact one_ne_zero
    · exact div_ne_zero (star_ne_zero.mpr h) h
  have hrz : r*z = star z := by
    by_cases h : z = 0
    · simp [r,h]
    · rw [show r = star z/z from if_neg h, div_mul_cancel₀ _ h]
  have hrz' : star z*r⁻¹ = z := by
    rw [← hrz, mul_comm r z, mul_assoc, mul_inv_cancel₀ hr, mul_one]
  have hh : A (1,1) (1,0) = star z := by
    have h := congrFun (congrFun hA.isHermitian.eq (1,1)) (1,0)
    exact h.symm
  let d := fun i : Basis => if i = (1,0) then r else 1
  let D := Matrix.diagonal d
  let E := Matrix.diagonal (fun i => (d i)⁻¹)
  have hD (i : Basis) : d i ≠ 0 := by dsimp [d]; split_ifs <;> first | assumption | exact one_ne_zero
  have hDU : IsUnit D.det := by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hD i)
  have hEU : IsUnit E.det := by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hD i))
  have hEq : partialTranspose A = D*A*E := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [partialTranspose,d,(h₁ (0,0)).1,(h₁ (0,1)).1,(h₁ (0,1)).2,
        (h₁ (1,0)).1,(h₁ (1,0)).2,(h₁ (1,1)).1,(h₁ (1,1)).2,h13,h31,hh,
        show A (1,0) (1,1)=z from rfl,hrz,hrz',mul_assoc,mul_inv_cancel₀ hr]
    · rw [← mul_assoc,mul_comm r _,mul_assoc,mul_inv_cancel₀ hr,mul_one]
    · exact hrz'.symm
  rw [hEq,Matrix.rank_mul_eq_left_of_isUnit_det E _ hEU,
    Matrix.rank_mul_eq_right_of_isUnit_det D _ hDU]

#print axioms lowRankNPTTwo_pt_rank_zero_product_basis

theorem lowRankNPTTwo_invertible_first_col (v : Qubit → ℂ) (hv : v ≠ 0) :
    ∃ M : Matrix Qubit Qubit ℂ, M.det ≠ 0 ∧ ∀ i, M i 0 = v i := by
  let M : Matrix Qubit Qubit ℂ := fun i j =>
    if j = 0 then v i else if v 0 = 0 then (if i = 0 then 1 else 0)
    else (if i = 1 then 1 else 0)
  refine ⟨M,?_,by intro i; simp [M]⟩
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := by intro h1; apply hv; funext i; fin_cases i <;> simp [h,h1]
    rw [Matrix.det_fin_two]
    norm_num [M,h,h1]
  · rw [Matrix.det_fin_two]
    norm_num [M,h]

theorem lowRankNPTTwo_pt_local_congruence (M N : Matrix Qubit Qubit ℂ) (A : Operator) :
    partialTranspose ((M ⊗ₖ N)ᴴ * A * (M ⊗ₖ N)) =
      (M ⊗ₖ N.map star)ᴴ * partialTranspose A * (M ⊗ₖ N.map star) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [partialTranspose,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two,Qubit,Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.map_apply,
    star_mul,star_star]
  ring

theorem lowRankNPTTwo_pt_rank_of_product_kernel {A : Operator} (hA : A.PosSemidef)
    (hT : (partialTranspose A).PosSemidef) {u v : Qubit → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hz : A *ᵥ (fun x : Basis => u x.1 * v x.2) = 0) :
    (partialTranspose A).rank = A.rank := by
  obtain ⟨M,hM,hM0⟩ := lowRankNPTTwo_invertible_first_col u hu
  obtain ⟨N,hN,hN0⟩ := lowRankNPTTwo_invertible_first_col v hv
  let T := M ⊗ₖ N
  let S := M ⊗ₖ N.map star
  have hTdet : IsUnit T.det := by
    rw [show T = M ⊗ₖ N from rfl,Matrix.det_kronecker]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hN))
  have hN' : (N.map star).det ≠ 0 := by
    have h : (N.map star).det = star N.det := by
      rw [Matrix.det_fin_two,Matrix.det_fin_two]
      simp only [Matrix.map_apply,star_sub,star_mul]
      ring
    rw [h]
    exact star_ne_zero.mpr hN
  have hSdet : IsUnit S.det := by
    rw [show S = M ⊗ₖ N.map star from rfl,Matrix.det_kronecker]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hN'))
  have hA' : (Tᴴ*A*T).PosSemidef := hA.conjTranspose_mul_mul_same T
  have hpt : partialTranspose (Tᴴ*A*T) = Sᴴ*partialTranspose A*S :=
    lowRankNPTTwo_pt_local_congruence M N A
  have hT' : (partialTranspose (Tᴴ*A*T)).PosSemidef :=
    hpt.symm ▸ hT.conjTranspose_mul_mul_same S
  have hA0 : (Tᴴ*A*T) (0,0) (0,0)=0 := by
    have hq : (A*T).col (0,0) = 0 := by
      funext i
      have h := congrFun hz i
      simp only [Matrix.col_apply,Matrix.mul_apply,T,Matrix.kroneckerMap_apply,hM0,hN0,
        Matrix.mulVec,dotProduct,Pi.zero_apply] at h ⊢
      exact h
    rw [Matrix.mul_assoc]
    have hq' (j : Basis) : (A*T) j (0,0) = 0 := congrFun hq j
    simp [Matrix.mul_apply,hq']
  have h := lowRankNPTTwo_pt_rank_zero_product_basis hA' hT' hA0
  have hTH : IsUnit Tᴴ.det := by rw [Matrix.det_conjTranspose]; exact hTdet.star
  have hSH : IsUnit Sᴴ.det := by rw [Matrix.det_conjTranspose]; exact hSdet.star
  rw [hpt,Matrix.rank_mul_eq_left_of_isUnit_det S _ hSdet,
    Matrix.rank_mul_eq_right_of_isUnit_det Sᴴ _ hSH,
    Matrix.rank_mul_eq_left_of_isUnit_det T _ hTdet,
    Matrix.rank_mul_eq_right_of_isUnit_det Tᴴ _ hTH] at h
  exact h

#print axioms lowRankNPTTwo_pt_rank_of_product_kernel


theorem lowRankNPTTwo_det_zero_product {x : Basis → ℂ} (hx : x ≠ 0)
    (hd : (lowRankCoefficientMatrix x).det = 0) :
    ∃ u v : Qubit → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ x = fun i => u i.1 * v i.2 := by
  let X := lowRankCoefficientMatrix x
  have Xnz : X ≠ 0 := by
    intro he
    apply hx
    funext ⟨i,j⟩
    exact congrArg (fun M : LowRankCoefficientMatrix => M i j) he
  have hp : ∃ (i j : Qubit), X i j ≠ 0 := by
    by_contra! hn
    exact Xnz (by ext i j; exact hn i j)
  obtain ⟨i₀,j₀,h₀⟩ := hp
  have hminor (i j k l : Qubit) : X i j * X k l = X i l * X k j := by
    have he : X.det = 0 := hd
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
  have he (i j : Qubit) : x (i,j) = u i * v j := by
    change X i j = X i j₀ * (X i₀ j / X i₀ j₀)
    rw [← mul_div_assoc]
    exact (eq_div_iff h₀).mpr (hminor i j i₀ j₀)
  refine ⟨u,v,?_,?_,funext fun i => he i.1 i.2⟩
  · intro hz
    exact h₀ (congrFun hz i₀)
  · intro hz
    have hh := congrFun hz j₀
    change X i₀ j₀ / X i₀ j₀ = 0 at hh
    rw [div_self h₀] at hh
    exact one_ne_zero hh

theorem lowRankNPTTwo_quadratic_complex_root {a b c : ℂ} (ha : a ≠ 0) :
    ∃ t : ℂ, a*t^2+b*t+c=0 := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) (n := 2) (by decide)
  refine ⟨(s-b)/(2*a),?_⟩
  field_simp [ha]
  linear_combination hs

theorem lowRankNPTTwo_ker_contains_product {A : Operator} (hr : A.rank ≤ 2) :
    ∃ u v : Qubit → ℂ, u ≠ 0 ∧ v ≠ 0 ∧
      A *ᵥ (fun i : Basis => u i.1 * v i.2) = 0 := by
  let K := LinearMap.ker A.mulVecLin
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  have h4 : Module.finrank ℂ (Basis → ℂ) = 4 := by simp [Basis,Qubit]
  change A.rank + Module.finrank ℂ K = _ at hd
  rw [h4] at hd
  have hK : 2 ≤ Module.finrank ℂ K := by omega
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank ℂ K by omega)
  have he : ∃ y : K, ¬ ∃ c : ℂ, c • x = y := by
    by_contra! h
    have hl := finrank_le_one x h
    omega
  obtain ⟨y,hy⟩ := he
  have hx' : (x : Basis → ℂ) ≠ 0 := fun h => hx (Subtype.ext h)
  have hy' : (y : Basis → ℂ) ≠ 0 := fun h => hy ⟨0,by simpa using (Subtype.ext h).symm⟩
  suffices H : ∃ z : K, (z : Basis → ℂ) ≠ 0 ∧
      (lowRankCoefficientMatrix (z : Basis → ℂ)).det = 0 by
    obtain ⟨z,hz,hdz⟩ := H
    obtain ⟨u,v,hu,hv,huv⟩ := lowRankNPTTwo_det_zero_product hz hdz
    exact ⟨u,v,hu,hv,huv ▸ z.property⟩
  let X := lowRankCoefficientMatrix (x : Basis → ℂ)
  let Y := lowRankCoefficientMatrix (y : Basis → ℂ)
  by_cases hY : Y.det=0
  · exact ⟨y,hy',hY⟩
  · let b := X 0 0 * Y 1 1 + Y 0 0 * X 1 1 - X 0 1 * Y 1 0 - Y 0 1 * X 1 0
    obtain ⟨t,ht⟩ := lowRankNPTTwo_quadratic_complex_root (b := b) (c := X.det) hY
    refine ⟨x+t•y,?_,?_⟩
    · intro hzero
      have he : x+t•y = 0 := Subtype.ext hzero
      by_cases ht0 : t=0
      · exact hx (by simpa [ht0] using he)
      · apply hy
        refine ⟨-(t⁻¹),?_⟩
        have he' : t • y = -x := by
          exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
        calc
          (-(t⁻¹)) • x = t⁻¹ • (-x) := by
            apply Subtype.ext
            funext i
            change (-(t⁻¹)) * (x : Basis → ℂ) i = t⁻¹ * (-(x : Basis → ℂ) i)
            ring
          _ = t⁻¹ • (t • y) := congrArg (fun z : K => t⁻¹ • z) he'.symm
          _ = y := by rw [smul_smul,inv_mul_cancel₀ ht0,one_smul]
    · have he : lowRankCoefficientMatrix ((x+t•y : K) : Basis → ℂ) = X+t•Y := by
        ext i j
        rfl
      rw [he]
      simp only [Matrix.det_fin_two] at ht
      rw [Matrix.det_fin_two]
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      dsimp [b] at ht
      linear_combination ht

theorem lowRankNPTTwo_pt_rank_ge_three_of_rank_ge_three {A : Operator} (hA : A.PosSemidef)
    (hT : (partialTranspose A).PosSemidef) (hr : 3 ≤ A.rank) :
    3 ≤ (partialTranspose A).rank := by
  by_contra! hn
  obtain ⟨u,v,hu,hv,hz⟩ := lowRankNPTTwo_ker_contains_product (A := partialTranspose A)
    (show (partialTranspose A).rank ≤ 2 by omega)
  have h := lowRankNPTTwo_pt_rank_of_product_kernel hT
    (show (partialTranspose (partialTranspose A)).PosSemidef by rwa [partialTranspose_involution])
    hu hv hz
  rw [partialTranspose_involution] at h
  omega

#print axioms lowRankNPTTwo_pt_rank_ge_three_of_rank_ge_three


theorem lowRankNPTTwo_matrix_rank_add_le (A B : Operator) :
    (A+B).rank ≤ A.rank+B.rank := by
  have h := LinearMap.rank_add_le A.mulVecLin B.mulVecLin
  have he : (A+B).mulVecLin = A.mulVecLin + B.mulVecLin := by
    ext x i
    simp [Matrix.mulVecLin_apply, Matrix.add_mulVec]
  change Cardinal.toNat (LinearMap.rank (A+B).mulVecLin) ≤
    Cardinal.toNat (LinearMap.rank A.mulVecLin) + Cardinal.toNat (LinearMap.rank B.mulVecLin)
  have ha : LinearMap.rank A.mulVecLin < Cardinal.aleph0 := Module.rank_lt_aleph0 _ _
  have hb : LinearMap.rank B.mulVecLin < Cardinal.aleph0 := Module.rank_lt_aleph0 _ _
  rw [he,← Cardinal.toNat_add ha hb]
  exact Cardinal.toNat_le_toNat h (Cardinal.add_lt_aleph0 ha hb)

theorem lowRankNPTTwo_product_pt_rank_le_one {x : Basis → ℂ} (hx : x ≠ 0)
    (hdet : (lowRankCoefficientMatrix x).det = 0) :
    (partialTranspose (Matrix.vecMulVec x (star x))).rank ≤ 1 := by
  obtain ⟨u,v,_,_,hv⟩ := lowRankNPTTwo_det_zero_product hx hdet
  let η : Basis → ℂ := fun i => u i.1 * star (v i.2)
  have hf : partialTranspose (Matrix.vecMulVec x (star x)) =
      Matrix.vecMulVec η (star η) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [partialTranspose,Matrix.vecMulVec_apply,Pi.star_apply,η,hv,star_mul,star_star]
    ring
  rw [hf]
  exact Matrix.rank_vecMulVec_le _ _

theorem lowRankNPTTwo_rank_one_dual_requires_nonzero_slack
    {N G C : Operator} {α β : ℝ}
    (hN : N.PosSemidef) (hN₁ : N.rank = 1) (hNtr : N.trace = 1)
    (hα : 0 < α) (hβ : 0 < β) (hG : G.PosSemidef) (hG₂ : G.rank = 2)
    (hDual : G + C = (α : ℂ) • (1:Operator) - (β : ℂ) • partialTranspose N) :
    C ≠ 0 := by
  obtain ⟨x,hx⟩ := lowRank_rankOne_psd_exists_pure hN hNtr hN₁
  have hxt : (Matrix.vecMulVec x (star x)).trace = 1 := hx ▸ hNtr
  have hx₀ : x ≠ 0 := by intro h; simp [h] at hxt
  by_cases hp : IsUnit (lowRankCoefficientMatrix x)
  · obtain ⟨U,V,a,b,ha,hb,hab,hUv⟩ := lowRank_pure_schmidt_of_invertible x hxt hp
    exact lowRankNPTTwo_schmidt_dual_requires_nonzero_slack ha.le hb.le (by linarith)
      hα hβ (hx.trans hUv) hG hG₂ hDual
  · have hdet : (lowRankCoefficientMatrix x).det = 0 := by
      by_contra! h
      exact hp ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    have h₁ : (partialTranspose N).rank ≤ 1 := hx ▸ lowRankNPTTwo_product_pt_rank_le_one hx₀ hdet
    intro hC
    rw [hC,add_zero] at hDual
    have he : (α : ℂ) • (1:Operator) = G + (β : ℂ) • partialTranspose N := by
      rw [hDual,sub_add_cancel]
    have h₂ := lowRankNPTTwo_matrix_rank_add_le G ((β : ℂ) • partialTranspose N)
    rw [← he, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (Complex.ofReal_ne_zero.mpr hα.ne')), Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne')), hG₂,Matrix.rank_one] at h₂
    have h4 : Fintype.card Basis = 4 := by decide
    omega

#print axioms lowRankNPTTwo_rank_one_dual_requires_nonzero_slack

end Vienna08
