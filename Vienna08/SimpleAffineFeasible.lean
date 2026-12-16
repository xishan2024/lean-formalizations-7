module
public import Vienna08.SimpleProjectiveAnalytic
public import Vienna08.SimpleOptimizerChart

@[expose] public section
open Matrix Set
open scoped ComplexOrder

namespace Vienna08
set_option maxHeartbeats 1400000

theorem manuscriptSimpleChart_PPT_of_le {R w x s : ℝ} (hx : 0 < x)
    (hw : |w| < R) (hr : x^2+s^2 < 1) (hR : x^2+w^2 ≤ R^2) :
    isPPT (rho R w x s) := by
  have hR0 : 0 < R := (abs_nonneg w).trans_lt hw
  have hw' := abs_lt.mp hw
  have hb : 0 < R+w := by linarith
  have he : 0 < R-w := by linarith
  let A := rho R w x s
  have hA : A.PosDef := positiveDefinite_iff_matrix.mp
    (rho_positiveDefinite R w x s (by linarith) (by nlinarith) (by nlinarith) hb he)
  have hshape : cornerShape A := by
    intro i j hij hc
    exact (ite_eq_right hij).trans (ite_eq_right hc)
  have hD : (evenDiagonal A).PosDef :=
    Matrix.posDef_diagonal_iff.mpr (fun i => hA.diag_pos (i := (i,i)))
  let a := Real.sqrt (R+w)
  have ha : 0 < a := Real.sqrt_pos.2 hb
  have ha2 : a^2 = R+w := Real.sq_sqrt hb.le
  have hxy : (x/a)^2 ≤ R-w := by
    rw [div_pow,div_le_iff₀ (pow_pos ha 2),ha2]
    nlinarith
  let d := R-w-(x/a)^2
  have hd : 0 ≤ d := sub_nonneg.mpr hxy
  let E : Matrix Qubit Qubit ℂ := Matrix.diagonal (fun i => if i=0 then 0 else (d : ℂ))
  have hE : E.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    split_ifs
    · exact le_rfl
    · exact_mod_cast hd
  have hxya : a*(x/a)=x := by rw [mul_comm]; exact div_mul_cancel₀ _ ha.ne'
  let vec : Qubit → ℂ := fun i => if i=0 then (a : ℂ) else ((x/a : ℝ) : ℂ)
  let b : ℝ := 1/(2*(1+R))
  have hO : (transposedOddBlock A).PosSemidef := by
    have heq : transposedOddBlock A = b • (Matrix.vecMulVec vec (star vec) + E) := by
      ext i j
      rcases qubitZeroOrOne i with rfl|rfl <;> rcases qubitZeroOrOne j with rfl|rfl
      all_goals simp [Matrix.smul_apply,Matrix.add_apply,E,Matrix.diagonal_apply]
      · change ((R : ℂ)+(w : ℂ))/(2*(1+(R : ℂ))) =
          (b : ℂ)*((a : ℂ)*star (a : ℂ))
        rw [Complex.star_def,Complex.conj_ofReal]
        have hy : (R+w)/(2*(1+R)) = b*(a*a) := by
          rw [← pow_two,ha2]; dsimp [b]; ring
        exact_mod_cast hy
      · change (x : ℂ)/(2*(1+(R : ℂ))) =
          (b : ℂ)*((a : ℂ)*star ((x/a : ℝ) : ℂ))
        rw [Complex.star_def,Complex.conj_ofReal]
        have hy : x/(2*(1+R)) = b*(a*(x/a)) := by rw [hxya]; dsimp [b]; ring
        exact_mod_cast hy
      · change (x : ℂ)/(2*(1+(R : ℂ))) =
          (b : ℂ)*(((x/a : ℝ) : ℂ)*star (a : ℂ))
        rw [Complex.star_def,Complex.conj_ofReal]
        have hy : x/(2*(1+R)) = b*((x/a)*a) := by rw [mul_comm (x/a) a,hxya]; dsimp [b]; ring
        exact_mod_cast hy
      · rw [← mul_add]
        change ((R : ℂ)-(w : ℂ))/(2*(1+(R : ℂ))) =
          (b : ℂ)*((((x/a : ℝ) : ℂ)*star ((x/a : ℝ) : ℂ))+(d : ℂ))
        rw [Complex.star_def,Complex.conj_ofReal]
        have hy : (R-w)/(2*(1+R)) = b*((x/a)*(x/a)+d) := by dsimp [b,d]; ring
        exact_mod_cast hy
    rw [heq]
    exact ((Matrix.posSemidef_vecMulVec_self_star _).add hE).smul (by dsimp [b]; positivity)
  have : Invertible (evenDiagonal A) := hD.isUnit.nonempty_invertible.some
  have hBlock : (Matrix.fromBlocks (evenDiagonal A) (0 : Matrix Qubit Qubit ℂ) 0
      (transposedOddBlock A)).PosSemidef := by
    have hsc := Matrix.PosDef.fromBlocks₁₁ (0 : Matrix Qubit Qubit ℂ) (transposedOddBlock A) hD
    simpa using hsc.mpr (by simpa using hO)
  have hPT' : ((partialTranspose A).submatrix evenOddBasis.symm evenOddBasis.symm).PosSemidef := by
    rw [partialTranspose_reindexed_cornerShape hshape]
    exact hBlock
  have hPT : (partialTranspose A).PosSemidef := by
    have h := hPT'.submatrix evenOddBasis
    rw [Matrix.submatrix_submatrix] at h
    have hid : ((⇑evenOddBasis.symm) ∘ evenOddBasis) = id :=
      funext (fun i => evenOddBasis.symm_apply_apply i)
    rwa [hid,Matrix.submatrix_id_id] at h
  exact ⟨⟨positiveSemidefinite_iff_matrix.mpr hA.posSemidef,rho_trace R w x s (by linarith)⟩,
    positiveSemidefinite_iff_matrix.mpr hPT⟩

def simpleAffineDomain (q : SimpleAffineCoord) : Prop :=
    q.1 < 1 ∧ |q.2.1| < q.1 ∧ 0 < q.2.2.1 ∧
      q.2.2.1^2+q.2.2.2^2 < (1-q.1)^2

theorem simpleAffineDomain_isOpen : IsOpen {q | simpleAffineDomain q} := by
  have h₁ : IsOpen {q : SimpleAffineCoord | q.1<1} := isOpen_lt continuous_fst continuous_const
  have h₂ : IsOpen {q : SimpleAffineCoord | |q.2.1| < q.1} :=
    isOpen_lt (by fun_prop) continuous_fst
  have h₃ : IsOpen {q : SimpleAffineCoord | 0<q.2.2.1} :=
    isOpen_lt continuous_const (by fun_prop)
  have h₄ : IsOpen {q : SimpleAffineCoord | q.2.2.1^2+q.2.2.2^2 < (1-q.1)^2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h₁.inter (h₂.inter (h₃.inter h₄))

theorem simpleAffineDomain_to_projective {q : SimpleAffineCoord} (h : simpleAffineDomain q) :
    let p := simpleAffineToProjective q
    |p.2.1| < p.1 ∧ 0 < p.2.2.1 ∧ p.2.2.1^2+p.2.2.2^2<1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hD : 0<1-q.1 := sub_pos.mpr h₁
  dsimp [simpleAffineToProjective]
  refine ⟨?_,div_pos h₃ hD,?_⟩
  · rw [abs_div,abs_of_pos hD]
    exact (div_lt_div_iff_of_pos_right hD).mpr h₂
  · rw [div_pow,div_pow,← add_div,div_lt_one (pow_pos hD _)]
    exact h₄

theorem simpleAffineDomain_positive {q : SimpleAffineCoord} (h : simpleAffineDomain q) :
    (simpleAffineDensity q).PosDef := by
  let p := simpleAffineToProjective q
  obtain ⟨hy,hx,hrs⟩ := simpleAffineDomain_to_projective h
  have h₁ : 1-q.1 ≠ 0 := (sub_pos.mpr h.1).ne'
  rw [simpleAffineDensity_projective h₁]
  have hy' := abs_lt.mp hy
  have hR : 0 < p.1 := (abs_nonneg _).trans_lt hy
  have hs : -(1:ℝ)<p.2.2.2 ∧ p.2.2.2<1 := by constructor <;> nlinarith
  exact positiveDefinite_iff_matrix.mp
    (rho_positiveDefinite _ _ _ _ (by linarith) (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [hy'.1]) (by linarith [hy'.2]))

theorem simpleAffineDomain_ppt {q : SimpleAffineCoord} (h : simpleAffineDomain q)
    (hc : q.2.2.1^2+q.2.1^2≤q.1^2) : isPPT (simpleAffineDensity q) := by
  obtain ⟨hy,hx,hrs⟩ := simpleAffineDomain_to_projective h
  have hD : 0<1-q.1 := sub_pos.mpr h.1
  have hC : (simpleAffineToProjective q).2.2.1^2+(simpleAffineToProjective q).2.1^2 ≤
      (simpleAffineToProjective q).1^2 := by
    dsimp [simpleAffineToProjective]
    rw [div_pow,div_pow,div_pow,← add_div]
    exact (div_le_div_iff_of_pos_right (pow_pos hD _)).mpr hc
  rw [simpleAffineDensity_projective hD.ne']
  exact manuscriptSimpleChart_PPT_of_le hx hy hrs hC

theorem simpleAffineDomain_objective_analytic {u : ℝ} {q : SimpleAffineCoord}
    (h : simpleAffineDomain q) : AnalyticAt ℝ simpleAffineObjective (u,q) := by
  obtain ⟨hy,hx,hrs⟩ := simpleAffineDomain_to_projective h
  exact simpleAffineObjective_analyticAt (sub_pos.mpr h.1).ne' hy hx hrs

end Vienna08
