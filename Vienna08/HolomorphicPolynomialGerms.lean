module
public import Vienna08.ExponentialWeightSubstitution

@[expose] public section

open Filter Polynomial Set
open scoped Topology RatFunc BigOperators

namespace Vienna08
set_option maxHeartbeats 2100000

theorem holomorphicGermEmbedding_add {u : ℝ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (u : ℂ)) (hg : AnalyticAt ℂ g (u : ℂ)) :
    holomorphicGermEmbedding (f+g) (hf.add hg) =
      holomorphicGermEmbedding f hf+holomorphicGermEmbedding g hg := by
  let H := AlgebraicGermField u
  let j := algebraMap (RealMeromorphicGerm u) H
  let a := algebraMap ℂ H Complex.I
  have vre : meromorphicGerm (fun t : ℝ => ((f+g) (t:ℂ)).re)
      (analyticAt_real_re (analyticAt_complex_restrict_real (hf.add hg))).meromorphicAt =
      meromorphicGerm (fun t : ℝ => (f t).re)
      (analyticAt_real_re (analyticAt_complex_restrict_real hf)).meromorphicAt +
      meromorphicGerm (fun t : ℝ => (g t).re)
      (analyticAt_real_re (analyticAt_complex_restrict_real hg)).meromorphicAt := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall (fun t => Complex.add_re (f t) (g t)))
  have vim : meromorphicGerm (fun t : ℝ => ((f+g) (t:ℂ)).im)
      (analyticAt_real_im (analyticAt_complex_restrict_real (hf.add hg))).meromorphicAt =
      meromorphicGerm (fun t : ℝ => (f t).im)
      (analyticAt_real_im (analyticAt_complex_restrict_real hf)).meromorphicAt +
      meromorphicGerm (fun t : ℝ => (g t).im)
      (analyticAt_real_im (analyticAt_complex_restrict_real hg)).meromorphicAt := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall (fun t => Complex.add_im (f t) (g t)))
  unfold holomorphicGermEmbedding splitComplexAnalyticGerm
  rw [vre,vim,map_add,map_add]
  ring

theorem holomorphicGermEmbedding_id (u : ℝ) :
    holomorphicGermEmbedding (u:=u) (id : ℂ → ℂ) analyticAt_id =
      algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u) (realParameterGerm u) := by
  unfold holomorphicGermEmbedding splitComplexAnalyticGerm
  simp only [id_eq,Complex.ofReal_re,Complex.ofReal_im]
  change _ + _ * algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u) 0 = _
  rw [map_zero,mul_zero,add_zero]
  rfl

theorem holomorphicGermEmbedding_pow {u : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (u:ℂ)) (n : ℕ) :
    holomorphicGermEmbedding (f^n) (hf.pow n) = (holomorphicGermEmbedding f hf)^n := by
  induction n with
  | zero =>
    change holomorphicGermEmbedding (fun _ => 1) _ = _
    rw [holomorphicGermEmbedding_const,map_one,pow_zero]
  | succ n ih =>
    have he : holomorphicGermEmbedding (f^(n+1)) (hf.pow (n+1)) =
        holomorphicGermEmbedding ((f^n)*f) ((hf.pow n).mul hf) :=
      (holomorphicGermEmbedding_eq_iff _ _).mpr (Eventually.of_forall (fun t => by simp [pow_succ]))
    rw [he,holomorphicGermEmbedding_mul (hf.pow n) hf,ih,pow_succ]

theorem complexPolynomial_eval_analytic (u : ℝ) (p : ℂ[X]) :
    AnalyticAt ℂ (fun z => p.eval z) (u:ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (Eventually.of_forall (fun z => by
      change p.eval z + q.eval z = (p+q).eval z
      rw [eval_add]))
  | monomial n a =>
    have hc : AnalyticAt ℂ (fun _ : ℂ => a) (u:ℂ) := analyticAt_const
    have hi : AnalyticAt ℂ (id : ℂ → ℂ) (u:ℂ) := analyticAt_id
    exact (hc.mul (hi.pow n)).congr (Eventually.of_forall (fun z => by
      change a*z^n = (monomial n a).eval z
      rw [eval_monomial]))

theorem holomorphicGermEmbedding_polynomial (u : ℝ) (p : ℂ[X]) :
    let T := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u) (realParameterGerm u)
    let e := evalTranscendentalRatFunc T (algebraicGerm_parameter_transcendental u)
    holomorphicGermEmbedding (fun z => p.eval z) (complexPolynomial_eval_analytic u p) =
      e (algebraMap ℂ[X] (RatFunc ℂ) p) := by
  let T := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u) (realParameterGerm u)
  let e := evalTranscendentalRatFunc T (algebraicGerm_parameter_transcendental u)
  change holomorphicGermEmbedding (fun z => p.eval z) (complexPolynomial_eval_analytic u p) =
    e (algebraMap ℂ[X] (RatFunc ℂ) p)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : holomorphicGermEmbedding (fun z => (p+q).eval z) (complexPolynomial_eval_analytic u (p+q)) =
        holomorphicGermEmbedding ((fun z => p.eval z)+(fun z => q.eval z))
          ((complexPolynomial_eval_analytic u p).add (complexPolynomial_eval_analytic u q)) :=
      (holomorphicGermEmbedding_eq_iff _ _).mpr (Eventually.of_forall (fun z => eval_add))
    rw [he,holomorphicGermEmbedding_add (complexPolynomial_eval_analytic u p) (complexPolynomial_eval_analytic u q),hp,hq,map_add,map_add]
  | monomial n a =>
    have he : holomorphicGermEmbedding (fun z => (monomial n a).eval z) (complexPolynomial_eval_analytic u (monomial n a)) =
        holomorphicGermEmbedding ((fun _ => a)*(id : ℂ → ℂ)^n)
          ((analyticAt_const (v:=a)).mul (analyticAt_id.pow n)) :=
      (holomorphicGermEmbedding_eq_iff _ _).mpr (Eventually.of_forall (fun z => eval_monomial))
    have hC : AnalyticAt ℂ (fun _ : ℂ => a) (u:ℂ) := analyticAt_const
    have hI : AnalyticAt ℂ (id : ℂ → ℂ) (u:ℂ) := analyticAt_id
    rw [he,holomorphicGermEmbedding_mul hC (hI.pow n),holomorphicGermEmbedding_const,
      holomorphicGermEmbedding_pow hI n,holomorphicGermEmbedding_id]
    rw [← C_mul_X_pow_eq_monomial, map_mul,map_pow,map_mul,map_pow]
    have hx : e (algebraMap ℂ[X] (RatFunc ℂ) X) = T := by
      rw [RatFunc.algebraMap_X]
      exact evalTranscendentalRatFunc_X _ _
    have ha : e (algebraMap ℂ[X] (RatFunc ℂ) (C a)) = algebraMap ℂ (AlgebraicGermField u) a := by
      rw [RatFunc.algebraMap_C]
      exact e.commutes _
    rw [ha,hx]

theorem holomorphicGermEmbedding_finset_sum {ι : Type*} (u : ℝ) (s : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ a, AnalyticAt ℂ (f a) (u:ℂ)) :
    holomorphicGermEmbedding (∑ i ∈ s,f i) (Finset.analyticAt_sum s (fun i _ => hf i)) =
      ∑ i ∈ s,holomorphicGermEmbedding (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (holomorphicGermEmbedding_const u 0).trans (map_zero _)
  | @insert i s hi ih =>
    have he : holomorphicGermEmbedding (∑ j ∈ insert i s,f j)
        (Finset.analyticAt_sum (insert i s) (fun j _ => hf j)) =
        holomorphicGermEmbedding (f i + ∑ j ∈ s,f j)
          ((hf i).add (Finset.analyticAt_sum s (fun j _ => hf j))) :=
      (holomorphicGermEmbedding_eq_iff _ _).mpr (Eventually.of_forall fun z => by rw [Finset.sum_insert hi])
    rw [he,holomorphicGermEmbedding_add (hf i) (Finset.analyticAt_sum s (fun j _ => hf j)),
      ih,Finset.sum_insert hi]

end Vienna08
