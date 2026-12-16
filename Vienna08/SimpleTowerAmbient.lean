module
public import Vienna08.SimpleActualGermCoordinates
public import Vienna08.SimpleCoverLiouvillianStep
public import Vienna08.OptimizerLiouvillianBase

@[expose] public section

open Differential
open scoped RatFunc

namespace Vienna08
set_option maxHeartbeats 1600000

theorem simpleMeromorphic_YZ_not_both_algebraic_in_closure {u : ℝ}
    (hu : SimpleParameter u) (hd : deriv simpleOptimumY u ≠ 0) :
    ¬ (IsAlgebraic (RatFunc ℝ) (optimizerAmbientMap u (simpleMeromorphicY hu)) ∧
      IsAlgebraic (RatFunc ℝ) (optimizerAmbientMap u (simpleMeromorphicZ hu))) := by
  rintro ⟨hy,hz⟩
  let J := optimizerAmbientMap u
  let t := realParameterGerm u
  have ht := realParameterGerm_transcendental u
  have ht' := optimizerInput_transcendental_real u
  have hy' := (isAlgebraic_ratFunc_eval_map_iff J ht ht').mp hy
  have hz' := (isAlgebraic_ratFunc_eval_map_iff J ht ht').mp hz
  apply simpleMeromorphic_pair_not_algebraic hu hd t
  exact ⟨IntermediateField.isAlgebraic_adjoin_iff.mp (isAlgebraic_adjoin_of_ratFunc ht hy'),
    IntermediateField.isAlgebraic_adjoin_iff.mp (isAlgebraic_adjoin_of_ratFunc ht hz')⟩

noncomputable def simpleAmbientChart {u : ℝ} (hu : SimpleParameter u) : AlgebraicGermField u :=
  optimizerAmbientMap u (simpleGerm_z hu + simpleGerm_w hu)

theorem simpleAmbient_branch {u : ℝ} (hu : SimpleParameter u) :
    let j := optimizerAmbientMap u
    let z := j (simpleGerm_z hu)
    let w := j (simpleGerm_w hu)
    let t := simpleAmbientChart hu
    let b := j (simpleGerm_b hu)
    let r := j (simpleGerm_r hu)
    simpleHypZ t=z ∧ simpleHypW t=w ∧
      (5/4)*b^2-optimizerInput u*b+simpleHypConstant t=0 ∧
      r^2=(simpleHypW t^2+b^2)/(1-simpleHypZ t)^2 ∧
      j (simpleMeromorphicY hu) = simpleCurveLogArg r ∧
      j (simpleMeromorphicZ hu) = simpleCurveLog (optimizerInput u) (simpleHypZ t) (simpleHypW t) b r ∧
      Differential.deriv (simpleCurveLog (optimizerInput u) (simpleHypZ t) (simpleHypW t) b r) =
        Differential.deriv (simpleCurveLogArg r)/simpleCurveLogArg r := by
  let j := optimizerAmbientMap u
  let z := j (simpleGerm_z hu)
  let w := j (simpleGerm_w hu)
  let t := simpleAmbientChart hu
  let b := j (simpleGerm_b hu)
  let r := j (simpleGerm_r hu)
  obtain ⟨h₁,h₂,h₃⟩ := simpleGerm_curve_polys hu
  have hZ : z^2-w^2=(1/10)^2 := by
    simpa only [z,w,map_sub,map_pow,map_div₀,map_one,map_ofNat] using congrArg j h₁
  have htw : t=z+w := by simp only [t,simpleAmbientChart,map_add,z,w,j]
  obtain ⟨_,hPZ,hPW⟩ := simpleHyp_chart hZ
  rw [← htw] at hPZ hPW
  have hb : (5/4)*b^2-optimizerInput u*b+simpleHypConstant t=0 := by
    unfold simpleHypConstant
    rw [hPZ,hPW]
    have hh := congrArg j h₂
    simp only [map_mul,map_add,map_sub,map_pow,map_div₀,map_ofNat,map_one,map_zero] at hh
    change (5/4)*b^2-optimizerInput u*b+(3/2)*z-(1/2)*w-1/4-(5/4)*(1/10)^2=0 at hh
    linear_combination hh
  have hD : 1-z ≠ 0 := by
    have hh := simpleGerm_curve_den_ne_zero hu
    intro he
    apply hh
    apply j.injective
    change j (1-simpleGerm_z hu)=j 0
    rw [map_sub,map_one,map_zero]
    exact he
  have hr : r^2=(simpleHypW t^2+b^2)/(1-simpleHypZ t)^2 := by
    rw [hPZ,hPW,eq_div_iff (pow_ne_zero 2 hD)]
    simpa only [z,w,b,r,map_mul,map_pow,map_sub,map_add,map_one] using congrArg j h₃
  have hY : j (simpleMeromorphicY hu) = simpleCurveLogArg r := by
    rw [simpleGerm_Y_formula hu]
    simp only [simpleCurveLogArg,map_div₀,map_add,map_sub,map_one,r]
  have hZ' : j (simpleMeromorphicZ hu) = simpleCurveLog (optimizerInput u) (simpleHypZ t) (simpleHypW t) b r := by
    rw [simpleGerm_Z_formula hu,hPZ,hPW]
    simp only [simpleCurveLog,map_mul,map_sub,map_div₀,map_one,map_ofNat,optimizerInput,j,z,w,b,r]
  refine ⟨hPZ,hPW,hb,hr,hY,hZ',?_⟩
  rw [← hY,← hZ']
  let J := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u)
  change (J (simpleMeromorphicZ hu))′ = (J (simpleMeromorphicY hu))′ / J (simpleMeromorphicY hu)
  rw [DifferentialAlgebra.deriv_algebraMap, DifferentialAlgebra.deriv_algebraMap,
    simpleMeromorphic_log_deriv hu,map_div₀]

theorem simpleAmbient_chart_not_mem_base {u : ℝ} (hu : SimpleParameter u)
    (hd : deriv simpleOptimumY u ≠ 0) :
    simpleAmbientChart hu ∉ optimizerInputClosure u := by
  intro ht
  let j := optimizerAmbientMap u
  let E := AlgebraicGermField u
  let F := optimizerInputClosure u
  let t := simpleAmbientChart hu
  let b := j (simpleGerm_b hu)
  let r := j (simpleGerm_r hu)
  obtain ⟨hz,hw,hb,hr,hY,hZ,_⟩ := simpleAmbient_branch hu
  let T : F := ⟨t,ht⟩
  have hA : simpleHypConstant t ∈ F := by
    let Q := simpleHypConstant T
    have h : F.val Q = simpleHypConstant t := by
      simp only [Q,simpleHypConstant,simpleHypZ,simpleHypW,map_add,map_sub,map_mul,map_pow,
        map_div₀,map_one,map_ofNat,T,t]
      rfl
    exact h ▸ Q.2
  have hW : simpleHypW t ∈ F := by
    let W := simpleHypW T
    have h : F.val W = simpleHypW t := by
      simp only [W,simpleHypW,map_add,map_sub,map_mul,map_pow,map_div₀,map_one,map_ofNat,T,t]
      rfl
    exact h ▸ W.2
  have hZ' : simpleHypZ t ∈ F := by
    let Z := simpleHypZ T
    have h : F.val Z = simpleHypZ t := by
      simp only [Z,simpleHypZ,map_add,map_sub,map_mul,map_pow,map_div₀,map_one,map_ofNat,T,t]
      rfl
    exact h ▸ Z.2
  have hU : optimizerInput u ∈ F := optimizerInput_mem_closure u
  have hB : b ∈ F := by
    have hb' : (5/4)*b^2-optimizerInput u*b+simpleHypConstant t=0 := hb
    have hc : ((5/2)*b-optimizerInput u)^2 = (optimizerInput u)^2-5*simpleHypConstant t := by
      linear_combination 5*hb'
    have hs : (5/2)*b-optimizerInput u ∈ F := by
      apply mem_intermediate_of_square F
      rw [hc,pow_two]
      exact F.sub_mem (F.mul_mem hU hU) (F.mul_mem (F.natCast_mem _) hA)
    rw [show b=(2/5)*(((5/2)*b-optimizerInput u)+optimizerInput u) by ring]
    exact F.mul_mem (F.div_mem (F.natCast_mem _) (F.natCast_mem _)) (F.add_mem hs hU)
  have hR : r ∈ F := by
    apply mem_intermediate_of_square F
    change r^2=(simpleHypW t^2+b^2)/(1-simpleHypZ t)^2 at hr
    rw [hr,pow_two,pow_two,pow_two]
    exact F.div_mem (F.add_mem (F.mul_mem hW hW) (F.mul_mem hB hB))
      (F.mul_mem (F.sub_mem F.one_mem hZ') (F.sub_mem F.one_mem hZ'))
  have hy' : j (simpleMeromorphicY hu) ∈ F := by
    rw [hY]
    exact F.div_mem (F.add_mem F.one_mem hR) (F.sub_mem F.one_mem hR)
  have hz' : j (simpleMeromorphicZ hu) ∈ F := by
    rw [hZ]
    unfold simpleCurveLog
    exact F.div_mem
      (F.mul_mem (F.mul_mem (F.mul_mem (F.mul_mem (F.natCast_mem _) hR) hB)
        (F.sub_mem F.one_mem hZ'))
        (F.sub_mem (F.mul_mem (F.div_mem (F.natCast_mem _) (F.natCast_mem _)) hZ')
          (F.div_mem F.one_mem (F.natCast_mem _))))
      (F.mul_mem hW (F.sub_mem (F.mul_mem (F.div_mem F.one_mem (F.natCast_mem _)) hB)
        (F.mul_mem hU hW)))
  exact simpleMeromorphic_YZ_not_both_algebraic_in_closure hu hd
    ⟨(optimizerInputClosure_mem_iff u _).mp hy',(optimizerInputClosure_mem_iff u _).mp hz'⟩

theorem simpleAmbient_chart_excluded_from_tower {u : ℝ} (hu : SimpleParameter u)
    (hd : deriv simpleOptimumY u ≠ 0)
    {G : IntermediateField ℂ (AlgebraicGermField u)}
    (hT : ClosedLiouvillianReach Differential.deriv (optimizerInputClosure u) G) :
    simpleAmbientChart hu ∉ G := by
  obtain ⟨_,_,hb,hr,_,_,hlog⟩ := simpleAmbient_branch hu
  exact simpleCover_tower_excludes_chart Differential.deriv hT
    (algebraicGerm_parameter_transcendental u) (optimizerInput_mem_closure u)
    hb hr hlog (fun _ hc => algebraicGerm_only_complex_constants u hc)
    (simpleAmbient_chart_not_mem_base hu hd)

end Vienna08
