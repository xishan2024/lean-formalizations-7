module
public import Vienna08.SimpleRadiusNonconstant

@[expose] public section

open Matrix Set
open scoped Topology ComplexOrder

namespace Vienna08

set_option maxHeartbeats 1400000

noncomputable def simpleRawChart (A : Operator) : ℝ × ℝ × ℝ × ℝ :=
  let a := (A (0,0) (0,0)).re
  let d := (A (1,1) (1,1)).re
  let b := (A (0,1) (0,1)).re
  let e := (A (1,0) (1,0)).re
  let c := (A (0,0) (1,1)).re
  ((b+e)/(a+d),(b-e)/(a+d),2*c/(a+d),(a-d)/(a+d))

theorem simpleRawChart_rho {R w x s : ℝ} (hR : 1+R ≠ 0) :
    simpleRawChart (rho R w x s) = (R,w,x,s) := by
  let A := rho R w x s
  have ha : (A (0,0) (0,0)).re = (1+s)/(2*(1+R)) := by
    change (((1+(s:ℂ))/(2*(1+(R:ℂ)))) : ℂ).re = _
    simp only [← Complex.ofReal_one,← Complex.ofReal_ofNat,← Complex.ofReal_add,
      ← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
  have hd : (A (1,1) (1,1)).re = (1-s)/(2*(1+R)) := by
    change (((1-(s:ℂ))/(2*(1+(R:ℂ)))) : ℂ).re = _
    simp only [← Complex.ofReal_one,← Complex.ofReal_ofNat,← Complex.ofReal_add,
      ← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
  have hb : (A (0,1) (0,1)).re = (R+w)/(2*(1+R)) := by
    change ((((R:ℂ)+(w:ℂ))/(2*(1+(R:ℂ)))) : ℂ).re = _
    simp only [← Complex.ofReal_one,← Complex.ofReal_ofNat,← Complex.ofReal_add,
      ← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
  have he : (A (1,0) (1,0)).re = (R-w)/(2*(1+R)) := by
    change ((((R:ℂ)-(w:ℂ))/(2*(1+(R:ℂ)))) : ℂ).re = _
    simp only [← Complex.ofReal_one,← Complex.ofReal_ofNat,← Complex.ofReal_add,
      ← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
  have hc : (A (0,0) (1,1)).re = x/(2*(1+R)) := by
    change (((x:ℂ)/(2*(1+(R:ℂ)))) : ℂ).re = _
    simp only [← Complex.ofReal_one,← Complex.ofReal_ofNat,← Complex.ofReal_add,
      ← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
  have hden : (A (0,0) (0,0)).re+(A (1,1) (1,1)).re=1/(1+R) := by
    rw [ha,hd]
    field_simp [hR]
    ring
  change simpleRawChart A = _
  unfold simpleRawChart
  dsimp only
  rw [hden,ha,hd,hb,he,hc]
  apply Prod.ext
  · dsimp only; field_simp [hR] <;> ring
  · apply Prod.ext
    · dsimp only; field_simp [hR] <;> ring
    · apply Prod.ext <;> dsimp only <;> field_simp [hR] <;> ring

theorem simpleRawChart_continuousAt {A : Operator} (hA : A.PosDef) :
    ContinuousAt simpleRawChart A := by
  let a := fun A : Operator => (A (0,0) (0,0)).re
  let d := fun A : Operator => (A (1,1) (1,1)).re
  let b := fun A : Operator => (A (0,1) (0,1)).re
  let e := fun A : Operator => (A (1,0) (1,0)).re
  let c := fun A : Operator => (A (0,0) (1,1)).re
  have ha : Continuous a := Complex.continuous_re.comp (operatorEntry (0,0) (0,0)).continuous
  have hd : Continuous d := Complex.continuous_re.comp (operatorEntry (1,1) (1,1)).continuous
  have hb : Continuous b := Complex.continuous_re.comp (operatorEntry (0,1) (0,1)).continuous
  have he : Continuous e := Complex.continuous_re.comp (operatorEntry (1,0) (1,0)).continuous
  have hc : Continuous c := Complex.continuous_re.comp (operatorEntry (0,0) (1,1)).continuous
  have hn : a A+d A ≠ 0 := (add_pos ((Complex.lt_def.mp (hA.diag_pos (i := (0,0)))).1)
    ((Complex.lt_def.mp (hA.diag_pos (i := (1,1)))).1)).ne'
  have hden := (ha.add hd).continuousAt (x := A)
  exact (((hb.add he).continuousAt.div hden hn).prodMk
    (((hb.sub he).continuousAt.div hden hn).prodMk
      (((continuous_const.mul hc).continuousAt.div hden hn).prodMk
        ((ha.sub hd).continuousAt.div hden hn))))

noncomputable def simpleOptimumRaw (u : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  simpleRawChart (affineState pauliBasis (simpleOptimizer u))

theorem simpleOptimumRaw_continuousAt {u : ℝ} (hu : SimpleParameter u) :
    ContinuousAt simpleOptimumRaw u := by
  have hA := positiveDefinite_iff_matrix.mp (simpleOptimizer_positive hu)
  have ha : Continuous (affineState pauliBasis) :=
    continuous_matrix (continuous_affineState_entry pauliBasis)
  have hcomp := ContinuousAt.comp (f := simpleOptimizer) (x := u) ha.continuousAt (simpleOptimizer_continuousAt hu)
  exact ContinuousAt.comp (f := fun t => affineState pauliBasis (simpleOptimizer t)) (x := u)
    (simpleRawChart_continuousAt hA) hcomp

noncomputable def simpleOptimumRadius (u : ℝ) : ℝ :=
  repeatedRadius (simpleOptimumRaw u).2.2.1 (simpleOptimumRaw u).2.2.2

theorem simpleOptimumRaw_concrete {u : ℝ} (hu : SimpleParameter u) :
    ∃ x η s r : ℝ, 0<x ∧ x^2+s^2<1 ∧
      simpleOptimumRaw u = (x*Real.cosh η,x*Real.sinh η,x,s) ∧ simpleOptimumRadius u=r ∧
      0<r ∧ r<1 ∧ r^2=x^2+s^2 ∧ s≠0 ∧
      (1/8 : ℝ)=(1+1/4)*x*Real.sinh η/(1+x*Real.cosh η) ∧
      ((1/2)*x+u*s-r^2)/(1-r^2)=(x*Real.cosh η-1/4)/(1+x*Real.cosh η) ∧
      ((1/2)*s-u*x)*repeatedLogH r=s*(x*Real.cosh η-1/4)/(x*(1+x*Real.cosh η)) := by
  obtain ⟨hq,hmin⟩ := simpleOptimizer_spec hu
  obtain ⟨x,η,s,r,hz,heq,hr,hr1,hr2,hδ,hm,hc,hcurve⟩ := simple_optimum_actual_curve hu hq hmin
  have hR : 1+x*Real.cosh η ≠ 0 := by
    have hh := mul_pos hz.1 (Real.cosh_pos η)
    linarith
  have hRaw : simpleOptimumRaw u = (x*Real.cosh η,x*Real.sinh η,x,s) := by
    unfold simpleOptimumRaw
    rw [heq]
    exact simpleRawChart_rho hR
  have hRad : simpleOptimumRadius u=r := by
    unfold simpleOptimumRadius
    rw [hRaw]
    have h := repeatedRadius_sq x s
    have hp := repeatedRadius_pos (s := s) hz.1
    nlinarith [mul_pos (show 0<repeatedRadius x s+r by positivity)
      (show 0<repeatedRadius x s+r by positivity)]
  have hs := (simple_stationary_denominators hu hz.1 hr hr1 hr2 hδ hm hc).1
  exact ⟨x,η,s,r,hz.1,hz.2,hRaw,hRad,hr,hr1,hr2,hs,hδ,hm,hc⟩

theorem simpleOptimumRaw_phi_and_stationarity {u : ℝ} (hu : SimpleParameter u) :
    let a := simpleOptimumRaw u
    let R := a.1
    let x := a.2.2.1
    let s := a.2.2.2
    let r := simpleOptimumRadius u
    0<x ∧ s≠0 ∧ 1+R≠0 ∧ 0<r ∧ r<1 ∧ r^2=x^2+s^2 ∧
      x^2=simpleRadiusPhi.eval R ∧
      ((1/2)*x+u*s-r^2)/(1-r^2)=(R-1/4)/(1+R) ∧
      ((1/2)*s-u*x)*repeatedLogH r=s*(R-1/4)/(x*(1+R)) := by
  obtain ⟨x,η,s,r,hx,hrs,hRaw,hRad,hr,hr1,hr2,hs,hδ,hm,hc⟩ := simpleOptimumRaw_concrete hu
  have hR : 1+x*Real.cosh η ≠ 0 := by have HH := Real.cosh_pos η; positivity
  have hρ := congrArg (fun v : ℝ => x^2*v) (Real.cosh_sq_sub_sinh_sq η)
  have hW : x*Real.sinh η=(1/10)*(1+x*Real.cosh η) := by
    have hh := (eq_div_iff hR).mp hδ
    linear_combination -(4/5 : ℝ)*hh
  have hW2 := congrArg (fun v : ℝ => v^2) hW
  dsimp only
  rw [hRaw,hRad]
  refine ⟨hx,hs,hR,hr,hr1,hr2,?_,hm,hc⟩
  simp only [simpleRadiusPhi,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_one]
  linear_combination -hρ-hW2

theorem simpleOptimumRadius_not_constant {S : Set ℝ} (hcon : IsPreconnected S)
    (hn : S.Nontrivial) (hS : ∀ u ∈ S, SimpleParameter u) :
    ¬ ∃ r, ∀ u ∈ S, simpleOptimumRadius u = r := by
  rintro ⟨r,hr⟩
  let f := simpleOptimumRaw
  let R := fun u => (f u).1
  let x := fun u => (f u).2.2.1
  let s := fun u => (f u).2.2.2
  have hC : ContinuousOn f S := fun t ht => (simpleOptimumRaw_continuousAt (hS t ht)).continuousWithinAt
  have hX := continuous_fst.continuousOn.comp
    (continuous_snd.continuousOn.comp (continuous_snd.continuousOn.comp hC (mapsTo_univ _ _))
      (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hS' := continuous_snd.continuousOn.comp
    (continuous_snd.continuousOn.comp (continuous_snd.continuousOn.comp hC (mapsTo_univ _ _))
      (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hR := continuous_fst.continuousOn.comp hC (mapsTo_univ _ _)
  obtain ⟨a,ha⟩ := hn.nonempty
  have hstat (t : ℝ) (ht : t ∈ S) := simpleOptimumRaw_phi_and_stationarity (hS t ht)
  have hrpos : 0<r := (hr a ha) ▸ (hstat a ha).2.2.2.1
  have hrlt : r<1 := (hr a ha) ▸ (hstat a ha).2.2.2.2.1
  apply simple_stationary_radius_not_constant hcon hn
    (r2 := r^2) (h := repeatedLogH r) (pow_ne_zero _ hrpos.ne') (by nlinarith)
    (x := x) (s := s) (R := R) hX hS' hR
  · exact fun t ht => (hstat t ht).1
  · exact fun t ht => (hstat t ht).2.1
  · exact fun t ht => (hstat t ht).2.2.1
  · intro t ht
    have hh := (hstat t ht).2.2.2.2.2.1
    rwa [hr t ht] at hh
  · exact fun t ht => (hstat t ht).2.2.2.2.2.2.1
  · intro t ht
    have hh := (hstat t ht).2.2.2.2.2.2.2.1
    rwa [hr t ht] at hh
  · intro t ht
    have hh := (hstat t ht).2.2.2.2.2.2.2.2
    rwa [hr t ht] at hh

end Vienna08
