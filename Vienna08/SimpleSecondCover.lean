module
public import Vienna08.SimpleTransverseIntersection
public import Vienna08.FormalSquareRoot
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

open Polynomial HahnSeries
open scoped PowerSeries LaurentSeries RatFunc

namespace Vienna08

section Series
variable {F : Type*} [Field F] [CharZero F]

theorem powerSeries_eval₂_center (p : F[X]) (t : F) :
    PowerSeries.constantCoeff (p.eval₂ PowerSeries.C (PowerSeries.C t + PowerSeries.X)) =
      p.eval t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | monomial n a => simp [eval₂_monomial,eval_monomial]

theorem powerSeries_eval₂_first (p : F[X]) (t : F) :
    PowerSeries.coeff 1 (p.eval₂ PowerSeries.C (PowerSeries.C t + PowerSeries.X)) =
      p.derivative.eval t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | monomial n a =>
    simp only [eval₂_monomial, derivative_monomial, eval_monomial, PowerSeries.coeff_one_mul,
      PowerSeries.coeff_one_pow, PowerSeries.constantCoeff_C, PowerSeries.coeff_C,
      ite_false, one_ne_zero, map_add, PowerSeries.coeff_one_X, zero_add,
      PowerSeries.constantCoeff_X, add_zero, zero_mul, mul_one]
    ring

theorem laurent_order_zero_of_powerSeries {P : F⟦X⟧}
    (h : PowerSeries.constantCoeff P ≠ 0) :
    (P : F⸨X⸩).order = 0 := by
  have hc : (P : F⸨X⸩).coeff 0 ≠ 0 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff]
    exact h
  apply le_antisymm (order_le_of_coeff_ne_zero hc)
  by_contra! hn
  have hz : (P : F⸨X⸩).coeff (P : F⸨X⸩).order = 0 := by
    rw [PowerSeries.coeff_coe,if_pos hn]
  exact (ne_zero_of_coeff_ne_zero hc) (coeff_order_eq_zero.mp hz)

theorem laurent_order_one_of_powerSeries {P : F⟦X⟧}
    (h₀ : PowerSeries.constantCoeff P = 0) (h₁ : PowerSeries.coeff 1 P ≠ 0) :
    (P : F⸨X⸩).order = 1 := by
  have hc : (P : F⸨X⸩).coeff 1 ≠ 0 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries]
    exact h₁
  apply le_antisymm (order_le_of_coeff_ne_zero hc)
  by_contra! hn
  have hz : (P : F⸨X⸩).coeff (P : F⸨X⸩).order = 0 := by
    by_cases hneg : (P : F⸨X⸩).order < 0
    · rw [PowerSeries.coeff_coe,if_pos hneg]
    · have he : (P : F⸨X⸩).order = 0 := by omega
      rw [he,show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,LaurentSeries.coeff_coe_powerSeries,
        PowerSeries.coeff_zero_eq_constantCoeff,h₀]
  exact (ne_zero_of_coeff_ne_zero hc) (coeff_order_eq_zero.mp hz)

noncomputable def simpleSeriesQuadratic (u : F) (A B : F⟦X⟧) : F⟦X⟧ :=
  PowerSeries.C (5/4) * B^2 - PowerSeries.C u * B + A

theorem simpleSeriesQuadratic_lift (u : F) (A : F⟦X⟧) {b : F}
    (h : (5/4)*b^2-u*b+PowerSeries.constantCoeff A=0)
    (hb : (5/2)*b-u ≠ 0) :
    ∃ B : F⟦X⟧, PowerSeries.constantCoeff B = b ∧ simpleSeriesQuadratic u A B = 0 := by
  let c := (5/2 : F)*b-u
  let S := PowerSeries.C (u^2)-PowerSeries.C (5:F)*A
  have hs : PowerSeries.constantCoeff S = c^2 := by
    simp only [S,map_sub,map_mul,PowerSeries.constantCoeff_C,c]
    linear_combination -5*h
  obtain ⟨D,hD,hD2⟩ := powerSeries_squareRoot_with_constant S hb hs
  let B := PowerSeries.C (2/5:F)*(PowerSeries.C u+D)
  refine ⟨B,?_,?_⟩
  · simp only [B,map_mul,map_add,PowerSeries.constantCoeff_C,hD,c]
    ring
  · letI : CharZero F⸨X⸩ := charZero_of_injective_algebraMap (algebraMap F F⸨X⸩).injective
    let j : F⟦X⟧ →+* F⸨X⸩ := HahnSeries.ofPowerSeries ℤ F
    let jF := algebraMap F F⸨X⸩
    have hJC (a : F) : j (PowerSeries.C a) = jF a :=
      (HahnSeries.ofPowerSeries_C a).trans (laurent_algebraMap_C a).symm
    apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
    change j (simpleSeriesQuadratic u A B)=j 0
    have hD' := congrArg j hD2
    simp only [S,map_pow,map_sub,map_mul,hJC,map_ofNat] at hD'
    simp only [simpleSeriesQuadratic,B,map_add,map_pow,map_sub,map_mul,map_zero,
      hJC,map_div₀,map_ofNat]
    linear_combination (1/5 : F⸨X⸩)*hD'

theorem simpleSeriesQuadratic_transverse (u I : F) (A W : F⟦X⟧)
    (hI : I^2=-1) (hw : PowerSeries.constantCoeff W ≠ 0)
    (h : (5/4)*(I*PowerSeries.constantCoeff W)^2-u*(I*PowerSeries.constantCoeff W)+
      PowerSeries.constantCoeff A=0)
    (hb : (5/2)*(I*PowerSeries.constantCoeff W)-u ≠ 0)
    (hs : PowerSeries.coeff 1 (simpleSeriesQuadratic u A (PowerSeries.C I * W)) ≠ 0) :
    ∃ B : F⟦X⟧, PowerSeries.constantCoeff B = I * PowerSeries.constantCoeff W ∧
        simpleSeriesQuadratic u A B = 0 ∧
        (↑(W^2+B^2 : F⟦X⟧) : F⸨X⸩).order = 1 := by
  obtain ⟨B,hB,hFB⟩ := simpleSeriesQuadratic_lift u A h hb
  refine ⟨B,hB,hFB,?_⟩
  let W' := PowerSeries.C I * W
  have hc : PowerSeries.constantCoeff W' = I * PowerSeries.constantCoeff W := by
    simp [W']
  have hd₀ : PowerSeries.constantCoeff (W'-B) = 0 := by simp [hc,hB]
  have hf : simpleSeriesQuadratic u A W' =
      (W'-B)*(PowerSeries.C (5/4:F)*(W'+B)-PowerSeries.C u) := by
    unfold simpleSeriesQuadratic at hFB ⊢
    linear_combination hFB
  have hd₁ : PowerSeries.coeff 1 (W'-B) ≠ 0 := by
    intro he
    apply hs
    change PowerSeries.coeff 1 (simpleSeriesQuadratic u A W') = 0
    simp only [hf, PowerSeries.coeff_one_mul, he, hd₀, zero_mul, mul_zero, add_zero]
  have hi : I ≠ 0 := by intro he; simp [he] at hI
  have hsum : PowerSeries.constantCoeff (B+W') ≠ 0 := by
    rw [map_add,hB,hc,← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hi hw)
  have hfac : W^2+B^2=(B-W')*(B+W') := by
    have hi' : (PowerSeries.C I : F⟦X⟧)^2 = -1 := by rw [← map_pow,hI,map_neg,map_one]
    unfold W'
    rw [mul_comm (B - PowerSeries.C I * W), ← sq_sub_sq, mul_pow,hi']
    ring
  apply laurent_order_one_of_powerSeries
  · simp [hfac,hB,hc]
  · rw [hfac,PowerSeries.coeff_one_mul]
    rw [show PowerSeries.constantCoeff (B-W')=0 by simp [hc,hB],mul_zero,add_zero]
    apply mul_ne_zero _ hsum
    intro he
    apply hd₁
    rw [show W'-B=-(B-W') by abel,map_neg,he,neg_zero]

end Series

section Chart

variable {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]

theorem simpleLevel_parameter_transcendental {I u : F}
    (hI : I^2=-1) (hu : Transcendental K u) :
    Transcendental K ((1/2 : F)+I*u) := by
  have hIa : IsAlgebraic K I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [hI]
    exact isAlgebraic_one.neg
  have hIn : I ≠ 0 := by intro he; simp [he] at hI
  have hhalf : IsAlgebraic K (1/2 : F) := by
    simpa only [map_div₀,map_one,map_ofNat] using (isAlgebraic_algebraMap (A := F) (1/2:K))
  intro h
  apply hu
  have h' := (h.sub hhalf).mul hIa.inv
  change IsAlgebraic K ((1/2+I*u-1/2)*I⁻¹) at h'
  rw [show (1/2+I*u-1/2 : F) = I*u by ring,mul_comm I u,mul_assoc,mul_inv_cancel₀ hIn,mul_one] at h'
  exact h'

theorem simple_secondCover_local_chart [IsAlgClosed F] {u : F} (hu : Transcendental K u) :
    ∃ t : F, ∃ B : F⟦X⟧,
      let T := (PowerSeries.C t + PowerSeries.X : F⟦X⟧)
      let T' := (T : F⸨X⸩)
      let W := simpleHypW T'
      let b := (B : F⸨X⸩)
      (5/4)*b^2-(algebraMap F F⸨X⸩ u)*b+simpleHypConstant T'=0 ∧
      (W^2+b^2).order=1 := by
  letI : CharZero F⸨X⸩ := charZero_of_injective_algebraMap (algebraMap F F⸨X⸩).injective
  obtain ⟨I,hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) (n := 2) (by decide)
  let c := (1/2 : F)+I*u
  have hc : Transcendental K c := simpleLevel_parameter_transcendental hI hu
  obtain ⟨t,ht,hw,hz,htr,hb,hpoint,hderiv⟩ := simpleLevel_intersection K hI hc
  let T := (PowerSeries.C t + PowerSeries.X : F⟦X⟧)
  let j : F⟦X⟧ →+* F⸨X⸩ := HahnSeries.ofPowerSeries ℤ F
  let jF := algebraMap F F⸨X⸩
  have hJC (a : F) : j (PowerSeries.C a) = jF a :=
    (HahnSeries.ofPowerSeries_C a).trans (laurent_algebraMap_C a).symm
  have hT₀ : PowerSeries.constantCoeff T = t := by simp [T]
  have htinv : T*T⁻¹=1 := PowerSeries.mul_inv_cancel T (by rwa [hT₀])
  have hTn : j T ≠ 0 := by
    intro he
    have h := congrArg j htinv
    rw [map_mul,he,zero_mul,map_one] at h
    exact zero_ne_one h
  have hTi : j T⁻¹ = (j T)⁻¹ := by
    apply mul_left_cancel₀ hTn
    rw [mul_inv_cancel₀ hTn, ← map_mul, htinv, map_one]
  let Z := PowerSeries.C (1/2:F)*(T+PowerSeries.C ((1/10:F)^2)*T⁻¹)
  let W := PowerSeries.C (1/2:F)*(T-PowerSeries.C ((1/10:F)^2)*T⁻¹)
  let A := PowerSeries.C (3/2:F)*Z - PowerSeries.C (1/2:F)*W -
    PowerSeries.C (1/4 + (5/4)*(1/10:F)^2)
  have hZc : PowerSeries.constantCoeff Z = simpleHypZ t := by
    simp only [Z, simpleHypZ,map_mul,map_add,PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_inv,hT₀]
    ring
  have hWc : PowerSeries.constantCoeff W = simpleHypW t := by
    simp only [W, simpleHypW,map_mul,map_sub,PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_inv,hT₀]
    ring
  have hAc : PowerSeries.constantCoeff A = simpleHypConstant t := by
    simp only [A,simpleHypConstant,map_mul,map_sub,PowerSeries.constantCoeff_C,hZc,hWc]
    ring
  have hZl : j Z=simpleHypZ (j T) := by
    simp only [Z,simpleHypZ,map_mul,map_add,hJC, map_div₀,map_pow,map_one,map_ofNat,hTi]
    ring
  have hWl : j W=simpleHypW (j T) := by
    simp only [W,simpleHypW,map_mul,map_sub,hJC, map_div₀,map_pow,map_one,map_ofNat,hTi]
    ring
  have hAl : j A=simpleHypConstant (j T) := by
    simp only [A,simpleHypConstant,map_mul,map_sub,hJC, map_div₀,map_add,map_pow,map_one,map_ofNat,hZl,hWl]
    ring
  let E := simpleSeriesQuadratic u A (PowerSeries.C I*W)
  have hEc : PowerSeries.constantCoeff E=0 := by
    simpa only [E,simpleSeriesQuadratic,map_add,map_sub,map_mul,map_pow,
      PowerSeries.constantCoeff_C,hWc,hAc] using hpoint
  let P : F[X] := (simpleLevelNum K).map (algebraMap K F) -
    Polynomial.C c * (simpleLevelDen K).map (algebraMap K F)
  have hp : P.derivative.eval t ≠ 0 := by
    change _ at hderiv
    unfold P
    rw [derivative_sub,derivative_C_mul,derivative_map,derivative_map,eval_sub,
      eval_mul,eval_C,eval_map,eval_map]
    exact hderiv
  have hl : P.eval₂ PowerSeries.C T = PowerSeries.C (4:F)*T^2*E := by
    apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
    change j (P.eval₂ PowerSeries.C T) = j (PowerSeries.C (4:F)*T^2*E)
    rw [hom_eval₂]
    have hcomp : j.comp PowerSeries.C = jF := by
      apply RingHom.ext
      exact hJC
    rw [hcomp]
    have hI' : (jF I)^2=-1 := by rw [← map_pow,hI,map_neg,map_one]
    have hZ2 := simpleHyp_zsq_sub_wsq hTn
    letI : Algebra K F⸨X⸩ := (jF.comp (algebraMap K F)).toAlgebra
    have hN := (simpleLevel_cross_multiply K hTn).1
    have hD := (simpleLevel_cross_multiply K hTn).2
    have hmap : (jF.comp (algebraMap K F)) = algebraMap K F⸨X⸩ :=
      rfl
    simp only [P,eval₂_sub,eval₂_mul,eval₂_C,eval₂_map,hmap,hN,hD,E,
      simpleSeriesQuadratic,map_mul,map_add,map_sub,map_pow,hJC,map_ofNat,map_one,map_div₀,hWl,hAl,c]
    simp only [eval₂_add,eval₂_mul,eval₂_C,map_div₀,map_ofNat,map_one]
    rw [mul_pow,hI']
    unfold simpleHypConstant
    linear_combination (norm := ring) -(5/4:F⸨X⸩)*4*(j T)^2*hZ2
  have hE₁ : PowerSeries.coeff 1 E ≠ 0 := by
    intro he
    apply hp
    rw [← powerSeries_eval₂_first]
    change PowerSeries.coeff 1 (P.eval₂ PowerSeries.C T) = 0
    simp only [hl, PowerSeries.coeff_one_mul, hEc, he, mul_zero, zero_mul, add_zero]
  obtain ⟨B,hB,hFB,hord⟩ := simpleSeriesQuadratic_transverse u I A W hI
    (by rwa [hWc]) (by simpa only [hWc,hAc] using hpoint) (by simpa only [hWc] using hb) hE₁
  refine ⟨t,B,?_,?_⟩
  · change (5/4)*(j B)^2-jF u*(j B)+simpleHypConstant (j T)=0
    have hh := congrArg j hFB
    simpa only [simpleSeriesQuadratic,map_add,map_sub,map_mul,map_zero,map_pow,
      hJC,map_div₀,map_ofNat,hAl] using hh
  · change (simpleHypW (j T)^2 + (j B)^2).order = 1
    rw [← hWl,← map_pow,← map_pow,← map_add]
    exact hord

end Chart

end Vienna08

namespace Vienna08
section Extension

variable {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]

noncomputable def simpleFirstPolynomial (u : F) : (RatFunc F)[X] :=
  Polynomial.C (5/4) * X^2 +
    Polynomial.C (-(algebraMap F (RatFunc F) u))*X +
    Polynomial.C (simpleHypConstant RatFunc.X)

theorem simpleFirstPolynomial_irreducible (u : F) : Irreducible (simpleFirstPolynomial u) :=
  simpleFirstCover_irreducible u

/-- A place at a simple zero of the second radicand on the first cover. -/
theorem simple_secondCover_numerator_not_square [IsAlgClosed F] {u : F}
    (hu : Transcendental K u) (r : AdjoinRoot (simpleFirstPolynomial u)) :
    (AdjoinRoot.of (simpleFirstPolynomial u) (simpleHypW RatFunc.X))^2 +
      (AdjoinRoot.root (simpleFirstPolynomial u))^2 ≠ r^2 := by
  obtain ⟨t,B,hq,hord⟩ := simple_secondCover_local_chart hu
  let T : F⸨X⸩ := (↑(PowerSeries.C t + PowerSeries.X : F⟦X⟧) : F⸨X⸩)
  let L : F⸨X⸩ := (B : F⸨X⸩)
  let U := algebraMap F F⸨X⸩
  have hT0 : T = single 1 1 + U t := by
    simp only [T,U,PowerSeries.coe_add,PowerSeries.coe_C,PowerSeries.coe_X,laurent_algebraMap_C]
    ac_rfl
  have hT : Transcendental F T := by
    intro ha
    apply laurent_single_one_transcendental (F := F)
    have hs := ha.sub (isAlgebraic_algebraMap (A := F⸨X⸩) t)
    change IsAlgebraic F (T-U t) at hs
    rwa [hT0,add_sub_cancel_right] at hs
  let e := evalTranscendentalRatFunc T hT
  have heX : e RatFunc.X = T := evalTranscendentalRatFunc_X _ _
  have heU : e (algebraMap F (RatFunc F) u) = U u := e.commutes u
  have hq' : (simpleFirstPolynomial u).eval₂ e.toRingHom L = 0 := by
    change (5/4)*L^2-U u*L+simpleHypConstant T=0 at hq
    rw [simpleFirstPolynomial,eval₂_add,eval₂_add,eval₂_mul,eval₂_mul,eval₂_pow,
      eval₂_X,eval₂_C,eval₂_C,eval₂_C]
    have eu' : e.toRingHom (algebraMap F (RatFunc F) u) = U u := heU
    have ex' : e.toRingHom RatFunc.X = T := heX
    simp only [map_div₀,map_ofNat,map_neg,map_sub,map_add,
      map_mul,map_pow,map_one,eu',simpleHypConstant,simpleHypZ,simpleHypW,ex']
    simpa only [simpleHypConstant,simpleHypZ,simpleHypW,neg_mul,sub_eq_add_neg] using hq
  let j : AdjoinRoot (simpleFirstPolynomial u) →+* F⸨X⸩ :=
    AdjoinRoot.lift e.toRingHom L hq'
  have hjroot : j (AdjoinRoot.root (simpleFirstPolynomial u)) = L := AdjoinRoot.lift_root hq'
  have hjw : j (AdjoinRoot.of (simpleFirstPolynomial u) (simpleHypW RatFunc.X)) = simpleHypW T := by
    rw [show j (AdjoinRoot.of (simpleFirstPolynomial u) (simpleHypW RatFunc.X)) =
      e (simpleHypW RatFunc.X) from AdjoinRoot.lift_of hq']
    simp only [simpleHypW,map_div₀,map_sub,map_pow,map_one,map_ofNat,heX]
  intro h
  have hh := congrArg j h
  rw [map_add,map_pow,map_pow,map_pow,hjw,hjroot] at hh
  change (simpleHypW T^2+L^2).order = 1 at hord
  rw [hh] at hord
  have hjr : j r ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2≠0),order_zero] at hord
    omega
  rw [pow_two,order_mul hjr hjr] at hord
  omega

theorem simpleHypZ_X_ne_one : simpleHypZ (RatFunc.X : RatFunc F) ≠ 1 := by
  let t := (RatFunc.X : RatFunc F)
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  intro h
  change simpleHypZ t=1 at h
  have hk : t^2-2*t+(1/10)^2=0 := by
    unfold simpleHypZ at h
    field_simp at h
    linear_combination h/100
  let P : F[X] := X^2-Polynomial.C 2*X+Polynomial.C ((1/10)^2)
  have hn : P ≠ 0 := by
    intro hz
    have hc := congrArg (fun q : F[X] => q.coeff 2) hz
    norm_num [P,Polynomial.coeff_sub,Polynomial.coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C] at hc
  apply hn
  apply (transcendental_iff_injective.mp RatFunc.transcendental_X)
  have he : aeval t P = 0 := by
    simpa only [P,map_add,map_sub,map_pow,map_mul,aeval_C,aeval_X,
      map_div₀,map_ofNat,map_one] using hk
  exact he.trans (map_zero _).symm

theorem simple_secondCover_irreducible [IsAlgClosed F] {u : F} (hu : Transcendental K u) :
    letI : Fact (Irreducible (simpleFirstPolynomial u)) := ⟨simpleFirstPolynomial_irreducible u⟩
    let f := simpleFirstPolynomial u
    let w := AdjoinRoot.of f (simpleHypW RatFunc.X)
    let z := AdjoinRoot.of f (simpleHypZ RatFunc.X)
    let b := AdjoinRoot.root f
    Irreducible ((X : (AdjoinRoot f)[X])^2 - Polynomial.C ((w^2+b^2)/(1-z)^2)) := by
  letI : Fact (Irreducible (simpleFirstPolynomial u)) := ⟨simpleFirstPolynomial_irreducible u⟩
  let f := simpleFirstPolynomial u
  let w := AdjoinRoot.of f (simpleHypW RatFunc.X)
  let z := AdjoinRoot.of f (simpleHypZ RatFunc.X)
  let b := AdjoinRoot.root f
  change Irreducible ((X : (AdjoinRoot f)[X])^2 - Polynomial.C ((w^2+b^2)/(1-z)^2))
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C]; decide
  · intro r hr
    have hz : 1-z ≠ 0 := by
      intro he
      apply (simpleHypZ_X_ne_one (F := F))
      apply (AdjoinRoot.of f).injective
      have h := (sub_eq_zero.mp he).symm
      simpa only [z,map_one] using h
    apply simple_secondCover_numerator_not_square hu (r*(1-z))
    unfold IsRoot at hr
    rw [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero, eq_div_iff (pow_ne_zero _ hz)] at hr
    rw [mul_pow]
    exact hr.symm

end Extension
end Vienna08
