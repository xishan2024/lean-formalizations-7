module
public import Vienna08.RepeatedAffineObjective
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
open Filter Set Matrix
open scoped Topology ComplexOrder
namespace Vienna08
set_option maxHeartbeats 1050000

def pairDotCLM (v : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem pairDotCLM_apply (v y : ℝ × ℝ) :
    pairDotCLM v y = v.1*y.1+v.2*y.2 := rfl

theorem clm_pair_basis (D : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ) (v : ℝ × ℝ) :
    D (0,v) = pairDotCLM v (D (0,(1,0)),D (0,(0,1))) := by
  have h : ((0 : ℝ),v) = v.1 • ((0 : ℝ),((1 : ℝ),(0 : ℝ))) +
      v.2 • ((0 : ℝ),((0 : ℝ),(1 : ℝ))) := by
    ext <;> simp
  rw [pairDotCLM_apply,h,map_add,map_smul,map_smul]
  rfl

theorem repeatedAffineDensity_positive_line {z : ℝ × ℝ}
    (hp : (repeatedAffineDensity z).PosDef) (v : ℝ × ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, (repeatedAffineDensity z+t • repeatedAffineDir v).PosDef := by
  let A := repeatedAffineDensity z
  let V := repeatedAffineDir v
  have hO : IsOpen {t : ℝ | positiveDefinite (A+t • V)} := by
    apply isOpen_positiveDefinite_family
    · intro i j
      simp only [Matrix.add_apply,Matrix.smul_apply]
      fun_prop
    · intro t
      exact hermitian_iff_matrix.mpr
        (hp.isHermitian.add ((repeatedAffineDir_hermitian v).smul (IsSelfAdjoint.all _)))
  have h0 : (0 : ℝ) ∈ {t : ℝ | positiveDefinite (A+t • V)} := by
    change positiveDefinite (A+0 • V)
    rw [zero_smul,add_zero]
    exact positiveDefinite_iff_matrix.mpr hp
  have hn : ∀ᶠ t : ℝ in 𝓝 0, positiveDefinite (A+t • V) := hO.mem_nhds h0
  exact hn.mono (fun _ ht => positiveDefinite_iff_matrix.mp ht)

theorem repeatedAffineGradient_derivative_pos {u x s : ℝ} (hu : RepeatedParameter u)
    (hx : 0 < x) (hxs : x^2+s^2 < 1) {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < pairDotCLM v
      (fderiv ℝ repeatedAffineGradient (u,repeatedProjectiveToAffine (x,s)) (0,v)) := by
  let z := repeatedProjectiveToAffine (x,s)
  let w := (u,z)
  let ψ := fun t : ℝ => (u,z+t • v)
  let F := repeatedAffineObjective
  let G := F ∘ ψ
  let A := repeatedAffineDensity z
  let V := repeatedAffineDir v
  have hA : A.PosDef := by
    change (repeatedAffineDensity (repeatedProjectiveToAffine (x,s))).PosDef
    rw [repeatedAffineDensity_ofProjective hx]
    exact positiveDefinite_iff_matrix.mp
      (rho_positiveDefinite x 0 x s (by linarith) (by nlinarith) (by nlinarith) (by simpa) (by simpa))
  have hψ₀ : ψ 0 = w := by simp [ψ,w]
  have hψD (t : ℝ) : HasDerivAt ψ (0,v) t := by
    have h := (((hasDerivAt_id t).smul_const ((0 : ℝ),v)).const_add w)
    have he : (fun y : ℝ => w+y • ((0 : ℝ),v)) = ψ := by
      funext y
      apply Prod.ext
      · change u+y*0=u
        ring
      · rfl
    simpa only [id_eq,one_smul,he] using h
  have hψ : Tendsto ψ (𝓝 0) (𝓝 w) := hψ₀ ▸ (hψD 0).continuousAt.tendsto
  have hf : AnalyticAt ℝ F w := repeatedAffineObjective_analyticAt hx hxs
  have hg : AnalyticAt ℝ repeatedAffineGradient w := repeatedAffineGradient_analyticAt hx hxs
  have he : deriv G =ᶠ[𝓝 (0 : ℝ)] fun t => pairDotCLM v (repeatedAffineGradient (ψ t)) := by
    filter_upwards [hψ hf.eventually_analyticAt] with t ht
    have ht' : AnalyticAt ℝ F (ψ t) := ht
    have hd := (ht'.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hψD t)).deriv
    change deriv G t = fderiv ℝ F (ψ t) (0,v) at hd
    rw [hd,clm_pair_basis]
    rfl
  have hder : HasDerivAt (deriv G)
      (pairDotCLM v (fderiv ℝ repeatedAffineGradient w (0,v))) 0 := by
    have hh : HasDerivAt (fun t => pairDotCLM v (repeatedAffineGradient (ψ t)))
        (pairDotCLM v (fderiv ℝ repeatedAffineGradient w (0,v))) 0 := by
      have hgg : HasFDerivAt repeatedAffineGradient (fderiv ℝ repeatedAffineGradient w) (ψ 0) :=
        hψ₀.symm ▸ hg.differentiableAt.hasFDerivAt
      exact (pairDotCLM v).hasFDerivAt.comp_hasDerivAt 0
        (hgg.comp_hasDerivAt 0 (hψD 0))
    exact hh.congr_of_eventuallyEq he
  have hline : G = fun t : ℝ => -traceLog (repeatedSpectrumFamily u) (A+t • V) := by
    funext t
    change -traceLog (repeatedSpectrumFamily u) (repeatedAffineDensity (z+t • v)) = _
    rw [repeatedAffineDensity_line]
  rw [hline] at hder
  have hsecond := hasDerivAt_deriv_negTraceLog_line (ρ := repeatedSpectrumFamily u) hA
    (repeatedAffineDensity_positive_line hA v)
  rw [hder.unique hsecond]
  exact traceLogCurvature_pos
    (positiveDefinite_iff_matrix.mp (repeatedSpectrumFamily_positiveDefinite hu))
    hA (repeatedAffineDir_hermitian v) (repeatedAffineDir_ne_zero hv)

end Vienna08
