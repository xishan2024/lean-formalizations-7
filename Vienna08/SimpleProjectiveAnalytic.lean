module
public import Vienna08.SimpleSpectralTrace
public import Vienna08.RepeatedObjectiveAnalytic

@[expose] public section
open Filter Set
open scoped Topology

namespace Vienna08
set_option maxHeartbeats 1400000

abbrev SimpleProjectiveSpace := ℝ × ℝ × ℝ × ℝ × ℝ

noncomputable def simpleProjectiveObjective (z : SimpleProjectiveSpace) : ℝ :=
  -traceLog (simpleSpectrumFamily z.1) (rho z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

theorem simpleProjectiveObjective_analyticAt {u R y x s : ℝ}
    (hy : |y| < R) (hx : 0 < x) (hrs : x^2+s^2 < 1) :
    AnalyticAt ℝ simpleProjectiveObjective (u,R,y,x,s) := by
  let b : SimpleProjectiveSpace := (u,R,y,x,s)
  let U : SimpleProjectiveSpace → ℝ := fun z => z.1
  let L : SimpleProjectiveSpace → ℝ := fun z => z.2.1
  let Y : SimpleProjectiveSpace → ℝ := fun z => z.2.2.1
  let X : SimpleProjectiveSpace → ℝ := fun z => z.2.2.2.1
  let S : SimpleProjectiveSpace → ℝ := fun z => z.2.2.2.2
  let r : SimpleProjectiveSpace → ℝ := fun z => repeatedRadius (X z) (S z)
  have hU : AnalyticAt ℝ U b := analyticAt_fst
  have hL : AnalyticAt ℝ L b := analyticAt_fst.comp analyticAt_snd
  have hY : AnalyticAt ℝ Y b := (analyticAt_fst.comp analyticAt_snd).comp analyticAt_snd
  have hX : AnalyticAt ℝ X b := ((analyticAt_fst.comp analyticAt_snd).comp analyticAt_snd).comp analyticAt_snd
  have hS : AnalyticAt ℝ S b := ((analyticAt_snd.comp analyticAt_snd).comp analyticAt_snd).comp analyticAt_snd
  have hq : AnalyticAt ℝ (fun z => (S z)^2+(X z)^2) b := (hS.pow 2).add (hX.pow 2)
  have hrr : AnalyticAt ℝ r b :=
    (realSqrt_analyticAt_of_pos (by change 0 < s^2+x^2; positivity)).comp hq
  have hR : 0 < R := (abs_nonneg y).trans_lt hy
  have hr : 0 < r b := repeatedRadius_pos hx
  have hr1 : r b < 1 := repeatedRadius_lt_one hx hrs
  have ha : AnalyticAt ℝ (fun z => S z/r z) b := hS.div hrr hr.ne'
  have hb : AnalyticAt ℝ (fun z => X z/r z) b := hX.div hrr hr.ne'
  have hden : AnalyticAt ℝ (fun z => 2*(1+L z)) b :=
    analyticAt_const.mul (analyticAt_const.add hL)
  have hdenN : (2:ℝ)*(1+L b) ≠ 0 := by change 2*(1+R) ≠ 0; positivity
  have hEV (k : Fin 4) : AnalyticAt ℝ (fun z => unequalChartEigenvalues (L z) (Y z) (r z) k) b := by
    unfold unequalChartEigenvalues
    apply AnalyticAt.div _ hden hdenN
    rcases fin_four_cases k with rfl|rfl|rfl|rfl <;> norm_num only [Fin.zero_eta,ite_true]
    · exact analyticAt_const.add hrr
    · exact analyticAt_const.sub hrr
    · exact hL.add hY
    · exact hL.sub hY
  have hWt (k : Fin 4) : AnalyticAt ℝ
      (fun z => unequalChartWeights (1/4) (1/8) (1/2) (U z) (S z/r z) (X z/r z) k) b := by
    unfold unequalChartWeights
    apply AnalyticAt.div_const
    rcases fin_four_cases k with rfl|rfl|rfl|rfl <;> norm_num only [Fin.zero_eta,ite_true]
    · exact (analyticAt_const.add (hU.mul ha)).add (analyticAt_const.mul hb)
    · exact (analyticAt_const.sub (hU.mul ha)).sub (analyticAt_const.mul hb)
    · exact analyticAt_const
    · exact analyticAt_const
  have hterms (k : Fin 4) : AnalyticAt ℝ (fun z =>
      Real.log (unequalChartEigenvalues (L z) (Y z) (r z) k) *
        unequalChartWeights (1/4) (1/8) (1/2) (U z) (S z/r z) (X z/r z) k) b :=
    (AnalyticAt.comp (f := fun z => unequalChartEigenvalues (L z) (Y z) (r z) k)
      (x := b) (analyticAt_log (unequalChartEigenvalues_pos hy hr hr1 k)) (hEV k)).mul (hWt k)
  have hsum := (Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin 4)) (fun k _ => hterms k)).neg
  apply hsum.congr
  have hyN : ∀ᶠ z in 𝓝 b, |Y z|<L z := (hY.continuousAt.abs.eventually_lt hL.continuousAt hy)
  have hxN : ∀ᶠ z in 𝓝 b, 0 < X z := (continuousAt_const.eventually_lt hX.continuousAt hx)
  have hrN : ∀ᶠ z in 𝓝 b, (X z)^2+(S z)^2 < 1 :=
    (((hX.pow 2).add (hS.pow 2)).continuousAt.eventually_lt continuousAt_const hrs)
  filter_upwards [hyN,hxN,hrN] with z hzy hzx hzr
  have h := unequal_traceLog_weighted (p:=1/4) (δ:=1/8) (v:=1/2) (u:=U z)
    hzy (repeatedRadius_pos hzx) (repeatedRadius_lt_one hzx hzr) (repeatedRadius_sq (X z) (S z)).symm
  exact congrArg Neg.neg h.symm

abbrev SimpleAffineCoord := ℝ × ℝ × ℝ × ℝ

/-- Coordinates (z,y,w,b) of the paper. This is affine in all four variables. -/
noncomputable def simpleAffineDensity (q : SimpleAffineCoord) : Operator :=
  fun i j =>
    if i=j then
      if i=(0,0) then (((1-q.1+q.2.2.2)/2 : ℝ) : ℂ)
      else if i=(1,1) then (((1-q.1-q.2.2.2)/2 : ℝ) : ℂ)
      else if i=(0,1) then (((q.1+q.2.1)/2 : ℝ) : ℂ)
      else (((q.1-q.2.1)/2 : ℝ) : ℂ)
    else if (i=(0,0) ∧ j=(1,1)) ∨ (i=(1,1) ∧ j=(0,0)) then ((q.2.2.1/2 : ℝ) : ℂ)
    else 0

noncomputable def simpleAffineToProjective (q : SimpleAffineCoord) : SimpleAffineCoord :=
  (q.1/(1-q.1),q.2.1/(1-q.1),q.2.2.1/(1-q.1),q.2.2.2/(1-q.1))

noncomputable def simpleProjectiveToAffine (q : SimpleAffineCoord) : SimpleAffineCoord :=
  (q.1/(1+q.1),q.2.1/(1+q.1),q.2.2.1/(1+q.1),q.2.2.2/(1+q.1))

theorem simpleProjectiveAffine_inverse {q : SimpleAffineCoord} (h : 1+q.1 ≠ 0) :
    simpleAffineToProjective (simpleProjectiveToAffine q) = q := by
  have he : 1-q.1/(1+q.1) = 1/(1+q.1) := by field_simp; ring
  rcases q with ⟨R,y,x,s⟩
  simp only [simpleAffineToProjective,simpleProjectiveToAffine,he,Prod.mk.injEq]
  simp [div_div_eq_mul_div, h]

theorem simpleAffineDensity_projective {q : SimpleAffineCoord} (h : 1-q.1 ≠ 0) :
    simpleAffineDensity q =
      let p := simpleAffineToProjective q
      rho p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hD : 1+q.1/(1-q.1)=1/(1-q.1) := by field_simp; ring
  have hDℂ : 1+(q.1:ℂ)/(1-(q.1:ℂ))=1/(1-(q.1:ℂ)) := by exact_mod_cast hD
  have hℂ : 1-(q.1:ℂ) ≠ 0 := by exact_mod_cast h
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  rcases qubitZeroOrOne i₁ with rfl|rfl <;> rcases qubitZeroOrOne i₂ with rfl|rfl <;>
    rcases qubitZeroOrOne j₁ with rfl|rfl <;> rcases qubitZeroOrOne j₂ with rfl|rfl
  all_goals
    norm_num [simpleAffineDensity, simpleAffineToProjective, rho,hD] <;>
      push_cast <;> simp only [hDℂ] <;> field_simp [hℂ] <;> ring

noncomputable def simpleAffineObjective (z : ℝ × SimpleAffineCoord) : ℝ :=
  -traceLog (simpleSpectrumFamily z.1) (simpleAffineDensity z.2)

theorem simpleAffineObjective_analyticAt {u : ℝ} {q : SimpleAffineCoord}
    (h : 1-q.1 ≠ 0)
    (hy : |(simpleAffineToProjective q).2.1| < (simpleAffineToProjective q).1)
    (hx : 0 < (simpleAffineToProjective q).2.2.1)
    (hrs : (simpleAffineToProjective q).2.2.1^2+(simpleAffineToProjective q).2.2.2^2<1) :
    AnalyticAt ℝ simpleAffineObjective (u,q) := by
  let b := (u,q)
  let T : ℝ × SimpleAffineCoord → SimpleProjectiveSpace := fun z => (z.1,simpleAffineToProjective z.2)
  have hZ : AnalyticAt ℝ (fun z : ℝ × SimpleAffineCoord => z.2.1) b := analyticAt_fst.comp analyticAt_snd
  have hY : AnalyticAt ℝ (fun z : ℝ × SimpleAffineCoord => z.2.2.1) b :=
    (analyticAt_fst.comp analyticAt_snd).comp analyticAt_snd
  have hX : AnalyticAt ℝ (fun z : ℝ × SimpleAffineCoord => z.2.2.2.1) b :=
    ((analyticAt_fst.comp analyticAt_snd).comp analyticAt_snd).comp analyticAt_snd
  have hS : AnalyticAt ℝ (fun z : ℝ × SimpleAffineCoord => z.2.2.2.2) b :=
    ((analyticAt_snd.comp analyticAt_snd).comp analyticAt_snd).comp analyticAt_snd
  have hD : AnalyticAt ℝ (fun z : ℝ × SimpleAffineCoord => 1-z.2.1) b := analyticAt_const.sub hZ
  have hT : AnalyticAt ℝ T b :=
    analyticAt_fst.prod ((hZ.div hD h).prod ((hY.div hD h).prod ((hX.div hD h).prod (hS.div hD h))))
  have hA : AnalyticAt ℝ simpleProjectiveObjective (T b) :=
    simpleProjectiveObjective_analyticAt hy hx hrs
  apply (hA.comp hT).congr
  filter_upwards [hD.continuousAt.eventually_ne h] with z hz
  change -traceLog (simpleSpectrumFamily z.1)
    (rho (simpleAffineToProjective z.2).1 (simpleAffineToProjective z.2).2.1
      (simpleAffineToProjective z.2).2.2.1 (simpleAffineToProjective z.2).2.2.2) =
      -traceLog (simpleSpectrumFamily z.1) (simpleAffineDensity z.2)
  rw [simpleAffineDensity_projective hz]

end Vienna08
