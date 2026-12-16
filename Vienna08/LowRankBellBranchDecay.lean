module
public import Vienna08.LowRankBellDecayReconstruction
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
open Matrix Set Filter Metric MeasureTheory
open scoped ComplexOrder Topology
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

theorem lowRank_velocity_of_local_inverse_time_branch {ρ : Operator} (hρ : ρ.PosSemidef)
    (y0 : Coord) (Q : ℝ × Coord → Coord) (hQ : ContDiffAt ℝ 1 Q (0,y0))
    (hp : ∀ᶠ p : ℝ × Coord in 𝓝 (0,y0), 0 < p.1 →
      inverseTiltedPath hρ p.2 (p.1⁻¹) = Q p) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ y ∈ ball y0 r, ∀ t > r⁻¹,
      ‖deriv (inverseTiltedPath hρ y) t‖ ≤ M * (t⁻¹)^2 := by
  let p0 : ℝ × Coord := (0,y0)
  let M := ‖fderiv ℝ Q p0‖ + 1
  have hF : ContinuousAt (fderiv ℝ Q) p0 := (hQ.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hbd : ∀ᶠ p in 𝓝 p0, ‖fderiv ℝ Q p‖ < M :=
    hF.norm.eventually_lt tendsto_const_nhds (by dsimp [M]; linarith)
  obtain ⟨S,hSN,hS⟩ := hQ.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨O,hOS,hOpen,hpO⟩ := _root_.mem_nhds_iff.mp hSN
  have hd : ∀ᶠ p in 𝓝 p0, DifferentiableAt ℝ Q p := by
    filter_upwards [hOpen.mem_nhds hpO] with p hp
    exact ((hS.mono hOS).differentiableOn (by norm_num) p hp).differentiableAt (hOpen.mem_nhds hp)
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hp.and (hbd.and hd))
  refine ⟨r,M,hr,by positivity,?_⟩
  intro y hy t ht
  have ht0 : 0 < t := (inv_pos.mpr hr).trans ht
  have htR : t⁻¹ < r := by simpa using inv_strictAnti₀ (inv_pos.mpr hr) ht
  let p : ℝ × Coord := (t⁻¹,y)
  have hpR : p ∈ ball p0 r := by
    change dist (t⁻¹,y) (0,y0) < r
    rw [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht0)]
    exact max_lt htR hy
  have fl : HasDerivAt (fun s : ℝ => (s⁻¹,y)) ((-(t⁻¹)^2),0) t := by
    have h := (hasDerivAt_inv ht0.ne').hasFDerivAt.prodMk (hasDerivAt_const t y).hasFDerivAt
    convert h.hasDerivAt using 2 <;> simp [ContinuousLinearMap.toSpanSingleton_apply,inv_pow]
  have hdq := (hR hpR).2.2.hasFDerivAt
  have hq := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (E := Coord) (F := ℝ × Coord) t hdq fl
  have heq : inverseTiltedPath hρ y =ᶠ[𝓝 t] (Q ∘ fun s : ℝ => (s⁻¹,y)) := by
    have hc := ((continuousAt_inv₀ ht0.ne').prodMk continuousAt_const :
      ContinuousAt (fun s : ℝ => (s⁻¹,y)) t).tendsto
    filter_upwards [hc (isOpen_ball.mem_nhds hpR),Ioi_mem_nhds ht0] with s hs hs0
    change (s⁻¹,y) ∈ ball p0 r at hs
    simpa only [Function.comp_apply,inv_inv] using (hR hs).1 (inv_pos.mpr hs0)
  rw [heq.deriv_eq,hq.deriv]
  have hx : ‖((-(t⁻¹)^2), (0 : Coord))‖ = (t⁻¹)^2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg _),norm_zero,
      max_eq_left (sq_nonneg _)]
  calc
    _ ≤ ‖fderiv ℝ Q p‖ * ‖((-(t⁻¹)^2),(0:Coord))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M*(t⁻¹)^2 := by rw [hx]; exact mul_le_mul_of_nonneg_right (hR hpR).2.1.le (sq_nonneg _)

theorem lowRank_uniform_inverse_sq_of_branches {ρ : Operator} (hρ : ρ.PosSemidef)
    (h : ∀ y0 ∈ initialTiltBall, ∃ Q : ℝ × Coord → Coord, ContDiffAt ℝ 1 Q (0,y0) ∧
      ∀ᶠ p : ℝ × Coord in 𝓝 (0,y0), 0 < p.1 →
        inverseTiltedPath hρ p.2 (p.1⁻¹) = Q p) :
    ∃ C T : ℝ, 0 ≤ C ∧ 0 < T ∧ ∀ y ∈ initialTiltBall, ∀ t > T,
      ‖deriv (inverseTiltedPath hρ y) t‖ ≤ C * (t⁻¹)^2 := by
  classical
  have hlocal (y0 : initialTiltBall) :
      ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ y ∈ ball (↑y0 : Coord) r, ∀ t > r⁻¹,
        ‖deriv (inverseTiltedPath hρ y) t‖ ≤ M * (t⁻¹)^2 := by
    obtain ⟨Q,hQ,hp⟩ := h y0 y0.2
    exact lowRank_velocity_of_local_inverse_time_branch hρ y0 Q hQ hp
  choose r M hr hM hdec using hlocal
  obtain ⟨J,hJ⟩ := initialTiltBall_compact.elim_finite_subcover
    (fun y : initialTiltBall => ball (↑y : Coord) (r y)) (fun _ => isOpen_ball)
    (by intro y hy; exact mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hr _)⟩)
  let C := ∑ i ∈ J, M i
  let T := 1+∑ i ∈ J, (r i)⁻¹
  refine ⟨C,T,Finset.sum_nonneg (fun i _ => hM i),?_,?_⟩
  · dsimp [T]
    have hs := Finset.sum_nonneg (s := J) (fun i _ => (inv_pos.mpr (hr i)).le)
    linarith
  · intro y hy t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hJ hy)
    obtain ⟨hiJ, hyi⟩ := mem_iUnion.mp hi
    have hTi : (r i)⁻¹ ≤ T := by
      have hs := Finset.single_le_sum (s := J) (f := fun j => (r j)⁻¹)
        (fun j _ => (inv_pos.mpr (hr j)).le) hiJ
      dsimp [T]
      linarith
    have hCi : M i ≤ C := Finset.single_le_sum (fun j _ => hM j) hiJ
    exact (hdec i y hyi t (hTi.trans_lt ht)).trans
      (mul_le_mul_of_nonneg_right hCi (sq_nonneg _))

theorem lowRankBell_reconstruction_of_inverse_time_branches
    (h : ∀ y0 ∈ initialTiltBall, ∃ Q : ℝ × Coord → Coord, ContDiffAt ℝ 1 Q (0,y0) ∧
      ∀ᶠ p : ℝ × Coord in 𝓝 (0,y0), 0 < p.1 →
        inverseTiltedPath (lowRankSchmidtPure_psd (1/2) (1/2)) p.2 (p.1⁻¹) = Q p) :
    ∃ A : Operator, isSeparable A ∧
      IsMinOn (operatorCrossEntropy lowRankBellInput) {S : Operator | isSeparable S} A ∧
      ∀ i : Fin 15, (∫ x in strictDomain pauliBasis, manuscriptWeight lowRankBellInput x i) /
        ((volume : Measure Coord) initialTiltBall).toReal = pauliCoordinates A i := by
  obtain ⟨C,T,hC,hT,hd⟩ := lowRank_uniform_inverse_sq_of_branches
    (lowRankSchmidtPure_psd (1/2) (1/2)) h
  exact lowRankBell_reconstruction_of_uniform_inverse_sq_speed hC hT hd

#print axioms lowRankBell_reconstruction_of_inverse_time_branches
end Vienna08
