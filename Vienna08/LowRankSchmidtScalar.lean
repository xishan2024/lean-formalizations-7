module
public import Vienna08.SpectralLogDerivative
public import Vienna08.LowRankPPTLogGap

@[expose] public section

open Matrix Set
open scoped ComplexOrder

namespace Vienna08

theorem lowRank_twice_log_lt_sub_inv {x : ℝ} (hx : 1 < x) :
    2 * Real.log x < x - x⁻¹ := by
  let f := fun y : ℝ => y - y⁻¹ - 2 * Real.log y
  have hcont : ContinuousOn f (Ici 1) := by
    have hp (y : ℝ) (hy : y ∈ Ici (1 : ℝ)) : y ≠ 0 := (zero_lt_one.trans_le hy).ne'
    exact (continuous_id.continuousOn.sub (continuous_id.continuousOn.inv₀ hp)).sub
      ((continuousOn_const (c := (2 : ℝ))).mul (Real.continuousOn_log.mono (fun y hy => hp y hy)))
  have hm : StrictMonoOn f (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hcont
    intro y hy
    have hy' : 1 < y := by simpa [interior_Ici] using hy
    have hy0 : 0 < y := zero_lt_one.trans hy'
    have hinv := (hasDerivAt_id y).inv hy0.ne'
    have hlog := Real.hasDerivAt_log hy0.ne'
    have hd := ((hasDerivAt_id y).sub hinv).sub (hlog.const_mul 2)
    change 0 < deriv f y
    have hd' : HasDerivAt f (1-(-1/y^2)-2*y⁻¹) y := by
      convert hd using 1
      · rfl
      · simp only [neg_div,id_eq]
    rw [hd'.deriv]
    have hEq : 1-(-1/y^2)-2*y⁻¹ = (y-1)^2/y^2 := by field_simp <;> ring
    rw [hEq]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hy')) (sq_pos_of_pos hy0)
  have h := hm (show (1 : ℝ) ∈ Ici 1 from le_rfl) hx.le hx
  dsimp [f] at h
  simp only [inv_one,sub_self,Real.log_one,mul_zero] at h
  linarith

theorem lowRank_log_mean_coefficient_lt_one_of_gt {a b : ℝ}
    (hb : 0 < b) (hab : b < a) :
    Real.sqrt (a*b) * scalarLogDivDiff a b < 1 := by
  have ha : 0 < a := hb.trans hab
  let x := Real.sqrt (a/b)
  have hratio : 1 < a/b := (lt_div_iff₀ hb).2 (by simpa using hab)
  have hx : 1 < x := by
    simpa [x] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hratio
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hxsq : x^2 = a/b := Real.sq_sqrt (div_nonneg ha.le hb.le)
  have habx : a = b*x^2 := by rw [hxsq]; field_simp
  have hs : Real.sqrt (a*b) = b*x := by
    have he : a*b = b^2*(a/b) := by field_simp <;> ring
    rw [he, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  have hl : Real.log a - Real.log b = 2 * Real.log x := by
    rw [habx, Real.log_mul hb.ne' (pow_ne_zero _ hx0.ne'), Real.log_pow]
    norm_num
  have h0 := lowRank_twice_log_lt_sub_inv hx
  have hmain : b*x * (2 * Real.log x) < a-b := by
    have h := mul_lt_mul_of_pos_left h0 (mul_pos hb hx0)
    calc
      _ < b*x * (x-x⁻¹) := h
      _ = a-b := by
        rw [habx]
        field_simp <;> ring
  rw [scalarLogDivDiff, ite_eq_right (ne_of_gt hab), hs, hl, ← mul_div_assoc]
  exact (div_lt_iff₀ (sub_pos.mpr hab)).2 (by simpa using hmain)

theorem lowRank_log_mean_coefficient_lt_one {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.sqrt (a*b) * scalarLogDivDiff a b < 1 := by
  rcases lt_or_gt_of_ne hab with hh | hh
  · have he : scalarLogDivDiff a b = scalarLogDivDiff b a := by
      rw [scalarLogDivDiff, scalarLogDivDiff, ite_eq_right hh.ne, ite_eq_right hh.ne.symm]
      rw [← neg_sub (Real.log a) (Real.log b), ← neg_sub a b, neg_div_neg_eq]
    rw [he, mul_comm a b]
    exact lowRank_log_mean_coefficient_lt_one_of_gt ha hh
  · exact lowRank_log_mean_coefficient_lt_one_of_gt hb hh

theorem lowRank_psd_cross_re_bound {A : Operator} (hA : A.PosSemidef)
    {i j : Basis} (hij : i ≠ j) :
    2 * (A i j).re ≤ (A i i).re + (A j j).re := by
  let e : Basis → Basis → ℂ := fun k => Pi.single k (1 : ℂ)
  let w := e i - e j
  have hstar (k : Basis) : star (e k) = e k := by
    funext a
    by_cases ha : a = k <;> simp [e,Pi.single_apply,ha]
  have he (k : Basis) (X : Basis → ℂ) : e k ⬝ᵥ X = X k := by
    dsimp [e]
    rw [dotProduct_comm, dotProduct_single_one]
  have hm (k : Basis) : A *ᵥ e k = fun l => A l k := Matrix.mulVec_single_one _ _
  have h := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg w)).1
  have hc : (A j i).re = (A i j).re := by
    have hconj := hA.isHermitian.apply i j
    exact (congrArg Complex.re hconj).trans (by simp)
  dsimp only [w] at h
  simp only [star_sub, hstar, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    he, hm, Complex.sub_re, hc] at h
  linarith

def lowRankSchmidtComplementMass (A : Operator) : ℝ :=
  (A (0,1) (0,1)).re + (A (1,0) (1,0)).re

theorem lowRank_PPT_Schmidt_offdiag_bound {A : Operator} (hA : isPPT A) :
    2 * (A (0,0) (1,1)).re ≤ lowRankSchmidtComplementMass A := by
  have hp := positiveSemidefinite_iff_matrix.mp hA.2
  exact lowRank_psd_cross_re_bound hp (i := (0,1)) (j := (1,0)) (by decide)

theorem lowRank_Schmidt_witness_leakage {A : Operator} (hA : isPPT A) {c : ℝ}
    (hc : 0 ≤ c) :
    (1-c) * lowRankSchmidtComplementMass A ≤
      1 - ((A (0,0) (0,0)).re + (A (1,1) (1,1)).re + 2*c*(A (0,0) (1,1)).re) := by
  have ht := congrArg Complex.re hA.1.2
  simp only [Basis,Qubit, Fintype.sum_prod_type, Fin.sum_univ_two,Complex.add_re,Complex.one_re] at ht
  have hh := mul_le_mul_of_nonneg_left (lowRank_PPT_Schmidt_offdiag_bound hA) hc
  unfold lowRankSchmidtComplementMass at *
  linarith only [ht,hh,show c*(2*(A (0,0) (1,1)).re)=2*c*(A (0,0) (1,1)).re by ring,
    mul_sub 1 c ((A (0,1) (0,1)).re + (A (1,0) (1,0)).re)]

#print axioms lowRank_log_mean_coefficient_lt_one
#print axioms lowRank_Schmidt_witness_leakage
end Vienna08
