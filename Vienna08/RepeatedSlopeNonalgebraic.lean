module
public import Vienna08.RepeatedOptimizerNonalgebraic

@[expose] public section

open Filter
open scoped Topology

namespace Vienna08

theorem repeatedOptimum_conic_and_denominator {u : ℝ} (hu : RepeatedParameter u) :
    let x := (repeatedOptimumZ u).1
    let s := (repeatedOptimumZ u).2
    stationaryConic (1/4) (1/2) u x s ∧
      x*(1+x)*((1/2)*s-u*x) ≠ 0 := by
  obtain ⟨hmem,hmin⟩ := repeatedOptimizer_spec hu
  obtain ⟨x,s,r,hdom,hq,_,_,_,hc,_,hd,_,_⟩ := repeated_optimum_curvePoint hu hmem hmin
  have he : repeatedOptimumZ u = (x,s) := by
    unfold repeatedOptimumZ
    rw [hq,repeatedChartCoordinates_rho hdom.1]
  rw [he]
  exact ⟨hc,mul_ne_zero (mul_ne_zero hdom.1.ne' (by linarith [hdom.1])) hd⟩

noncomputable def repeatedActualB (t : ℝ) :=
  repeatedRationalB (1/4) (1/2) t (repeatedOptimumZ t).1 (repeatedOptimumZ t).2

theorem repeatedActualB_meromorphic {u : ℝ} (hu : RepeatedParameter u) :
    MeromorphicAt repeatedActualB u := by
  have hx := (analyticAt_fst.comp (repeatedOptimumZ_analyticAt hu)).meromorphicAt
  have hs := (analyticAt_snd.comp (repeatedOptimumZ_analyticAt hu)).meromorphicAt
  have hp := MeromorphicAt.const (1/4 : ℝ) u
  have hv := MeromorphicAt.const (1/2 : ℝ) u
  have h1 := MeromorphicAt.const (1 : ℝ) u
  have ht := (analyticAt_id (𝕜 := ℝ) (z := u)).meromorphicAt
  exact ((hs.pow 2).mul (hx.sub hp)).div
    ((hx.mul (h1.add hx)).mul ((hv.mul hs).sub (ht.mul hx)))

noncomputable def repeatedMeromorphicB {u : ℝ} (hu : RepeatedParameter u) :
    RealMeromorphicGerm u := meromorphicGerm repeatedActualB (repeatedActualB_meromorphic hu)

theorem repeatedActualB_envelope {u : ℝ} (hu : RepeatedParameter u) :
    repeatedActualB u = (1+1/4)*deriv repeatedOptimalTraceLog u := by
  rw [(repeatedOptimalTraceLog_rational_deriv hu).deriv]
  change repeatedActualB u = (1+1/4)*(repeatedActualB u/(1+1/4))
  ring

theorem repeatedMeromorphic_conic {u : ℝ} (hu : RepeatedParameter u) :
    let x := repeatedMeromorphicX hu
    let s := repeatedMeromorphicS hu
    let p := algebraMap ℝ (RealMeromorphicGerm u) (1/4)
    let v := algebraMap ℝ (RealMeromorphicGerm u) (1/2)
    let t := realParameterGerm u
    (1+p)*s^2-t*(1+x)*s+(1+p-v)*x^2+(1-v)*x-p = 0 := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hu)] with t ht
  exact (repeatedOptimum_conic_and_denominator ht).1

theorem repeatedMeromorphicB_mul {u : ℝ} (hu : RepeatedParameter u) :
    let x := repeatedMeromorphicX hu
    let s := repeatedMeromorphicS hu
    let p := algebraMap ℝ (RealMeromorphicGerm u) (1/4)
    let v := algebraMap ℝ (RealMeromorphicGerm u) (1/2)
    let t := realParameterGerm u
    repeatedMeromorphicB hu * x * (1+x) * (v*s-t*x) = s^2*(x-p) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have ho : IsOpen {t | RepeatedParameter t} := isOpen_Ioo
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ho.mem_nhds hu)] with t ht
  let x := (repeatedOptimumZ t).1
  let s := (repeatedOptimumZ t).2
  change repeatedRationalB (1/4) (1/2) t x s * x * (1+x) * ((1/2)*s-t*x) = s^2*(x-1/4)
  calc
    _ = repeatedRationalB (1/4) (1/2) t x s * (x*(1+x)*((1/2)*s-t*x)) := by ring
    _ = _ := div_mul_cancel₀ _ (repeatedOptimum_conic_and_denominator ht).2

/-- The actual derivative of the optimal trace-log, scaled as in (6),
is not algebraic over the input rational-function field. -/
theorem repeatedMeromorphicB_not_algebraic_over_input {u : ℝ} (hu : RepeatedParameter u)
    (hd : deriv repeatedOptimumY u ≠ 0) :
    ¬ IsAlgebraic (IntermediateField.adjoin ℝ ({realParameterGerm u} : Set (RealMeromorphicGerm u)))
      (repeatedMeromorphicB hu) := by
  let E := RealMeromorphicGerm u
  let K := IntermediateField.adjoin ℝ ({realParameterGerm u} : Set E)
  intro hb
  let L := IntermediateField.adjoin K ({repeatedMeromorphicB hu} : Set E)
  let p : L := algebraMap ℝ L (1/4)
  let v : L := algebraMap ℝ L (1/2)
  let t : L := algebraMap K L ⟨realParameterGerm u,IntermediateField.subset_adjoin ℝ _ (Set.mem_singleton _)⟩
  let b : L := ⟨repeatedMeromorphicB hu,IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  have hp : p ≠ 0 := by
    change algebraMap ℝ L (1/4 : ℝ) ≠ 0
    exact (algebraMap ℝ L).injective.ne (by norm_num : (1/4 : ℝ) ≠ 0) |>.trans_eq (map_zero _)
  have hp1 : 1+p ≠ 0 := by
    change 1+algebraMap ℝ L (1/4) ≠ 0
    rw [← map_one (algebraMap ℝ L),← map_add]
    exact (algebraMap ℝ L).injective.ne (by norm_num : (1 : ℝ)+1/4 ≠ 0)
  have hc := repeatedMeromorphic_conic hu
  have he := repeatedMeromorphicB_mul hu
  have hx : IsAlgebraic L (repeatedMeromorphicX hu) :=
    repeatedB_algebraic_x (p := p) (v := v) (u := t) (B := b) hp hp1 hc he
  have hs : IsAlgebraic L (repeatedMeromorphicS hu) :=
    repeatedConic_algebraic_s (p := p) (v := v) (u := t) hp1 hx hc
  letI : Algebra.IsAlgebraic K L := IntermediateField.isAlgebraic_adjoin_simple hb.isIntegral
  exact repeatedOptimizer_not_algebraic_over_input hu hd
    ⟨IntermediateField.isAlgebraic_adjoin_iff.mp (hx.restrictScalars K),
      IntermediateField.isAlgebraic_adjoin_iff.mp (hs.restrictScalars K)⟩

/-- An ordinary point witnessing failure of algebraicity of the envelope
slope exists on every nonempty admissible open interval. -/
theorem repeatedSlope_non_algebraic_on_every_interval {a b : ℝ} (hab : a < b)
    (hS : ∀ t ∈ Set.Ioo a b, RepeatedParameter t) :
    ∃ u ∈ Set.Ioo a b, ∃ hu : RepeatedParameter u,
      ¬ IsAlgebraic (IntermediateField.adjoin ℝ
        ({realParameterGerm u} : Set (RealMeromorphicGerm u))) (repeatedMeromorphicB hu) := by
  have hd : ∃ u ∈ Set.Ioo a b, deriv repeatedOptimumY u ≠ 0 := by
    let S := Set.Ioo a b
    have ho : IsOpen S := isOpen_Ioo
    have hcon : IsPreconnected S := isPreconnected_Ioo
    let x := (2*a+b)/3
    let y := (a+2*b)/3
    have hx : x ∈ S := by change a < (2*a+b)/3 ∧ (2*a+b)/3 < b; constructor <;> linarith
    have hy : y ∈ S := by change a < (a+2*b)/3 ∧ (a+2*b)/3 < b; constructor <;> linarith
    have hxy : x ≠ y := by intro h; dsimp [x,y] at h; linarith
    change ∃ u ∈ S, deriv repeatedOptimumY u ≠ 0
    by_contra! h
    apply repeatedOptimumY_not_constant hS hcon ⟨x,hx,y,hy,hxy⟩
    have hdiff : DifferentiableOn ℝ repeatedOptimumY S := fun u hu =>
      (repeatedOptimumY_analyticAt (hS u hu)).differentiableAt.differentiableWithinAt
    exact ⟨repeatedOptimumY x, fun u hu =>
      ho.is_const_of_deriv_eq_zero hcon hdiff (fun t ht => h t ht) hu hx⟩
  obtain ⟨u,hu,hn⟩ := hd
  exact ⟨u,hu,hS u hu,repeatedMeromorphicB_not_algebraic_over_input (hS u hu) hn⟩

end Vienna08
