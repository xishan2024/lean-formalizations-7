module
public import Vienna08.LowRankNPTTwoSingular
public import Vienna08.LowRankNPTTwoPTRank
public import Vienna08.EntropyInteriorBoundary
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace Vienna08
set_option maxRecDepth 4500
set_option maxHeartbeats 650000

theorem lowRankNPTTwo_projected_resolvent {M N P : Operator}
    (hM : IsUnit M) (hN : IsUnit N) :
    M⁻¹*P = N⁻¹*P - M⁻¹*(M-N)*(N⁻¹*P) := by
  have hM' := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hN' := Matrix.mul_nonsing_inv N ((Matrix.isUnit_iff_isUnit_det _).mp hN)
  calc
    _ = N⁻¹*P - (M⁻¹*M)*(N⁻¹*P) + M⁻¹*(N*N⁻¹)*P := by rw [hM',hN',one_mul,mul_one,sub_self,zero_add]
    _ = _ := by noncomm_ring

theorem lowRankNPTTwo_augmented_projected_resolvent
    {A X N P : Operator} {t u : ℝ}
    (hM : IsUnit (logSegment (A+t • (X-A)) u))
    (hN : IsUnit (logSegment N u))
    (hproj : (N-A) * ((logSegment N u)⁻¹*P) = 0) :
    let R := (logSegment (A+t • (X-A)) u)⁻¹
    let S := (logSegment N u)⁻¹
    R*P = S*P - ((t*u) • R)*(X-A)*(S*P) := by
  let M := logSegment (A+t • (X-A)) u
  let T := logSegment N u
  change M⁻¹*P = T⁻¹*P-((t*u) • M⁻¹)*(X-A)*(T⁻¹*P)
  have hMT : M-T = (t*u) • (X-A) - u • (N-A) := by
    simp only [M,T,logSegment,smul_add,smul_smul, mul_comm u t]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul]
    ring
  rw [lowRankNPTTwo_projected_resolvent hM hN,hMT,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_assoc M⁻¹ (u • (N-A)) (T⁻¹*P),
    Matrix.smul_mul,hproj,smul_zero,mul_zero,sub_zero,Matrix.mul_smul]
  dsimp only [M,T]
  simp only [Matrix.smul_mul]

theorem lowRankNPTTwo_endpoint_derivative_support
    {g : ℝ → ℝ} {L d : ℝ} (h0 : g 0 = L)
    (hc : ContinuousWithinAt g (Ioo (0:ℝ) 1) 0)
    (hd : DifferentiableOn ℝ g (Ioo 0 1))
    (hderiv : Tendsto (deriv g) (𝓝[>] (0:ℝ)) (𝓝 d))
    (hmin : ∀ t ∈ Ioo (0:ℝ) 1, L ≤ g t)
    (hupper : ∀ t ∈ Ioo (0:ℝ) 1, g t ≤ (1-t)*L+t*g 1) :
    0 ≤ d ∧ d ≤ g 1-L := by
  have hi : Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) :=
    inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1)))
  have hR : HasDerivWithinAt g d (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv hd hc hi hderiv
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hR
  rw [show Ici (0:ℝ) \ {(0:ℝ)} = Ioi 0 from Ici_sdiff_left] at hs
  have hse : Tendsto (fun t : ℝ => (g t-L)/t) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    have he : slope g 0 = fun t : ℝ => (g t-L)/t := by
      funext t
      simp [slope_def_field,h0]
    rwa [← he]
  constructor
  · apply ge_of_tendsto hse
    filter_upwards [hi] with t ht
    exact div_nonneg (sub_nonneg.mpr (hmin t ht)) ht.1.le
  · apply le_of_tendsto hse
    filter_upwards [hi] with t ht
    exact (div_le_iff₀ ht.1).2 (by have h := hupper t ht; linarith)

#print axioms lowRankNPTTwo_endpoint_derivative_support

theorem lowRankNPTTwo_lower_identity_of_posDef {X : Operator} (hX : X.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ (X-δ • (1:Operator)).PosSemidef := by
  let e := hX.isHermitian.eigenvalues
  let U := hX.isHermitian.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ Operator U
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset Basis) e Finset.univ_nonempty
  have hδ : 0 < e j := hX.eigenvalues_pos j
  refine ⟨e j,hδ,?_⟩
  have heq : X - e j • (1:Operator) =
      F (diagonal fun i : Basis => ((e i-e j : ℝ) : ℂ)) := by
    have hF : F (diagonal fun i : Basis => (e i : ℂ)) = X := hX.isHermitian.spectral_theorem.symm
    have hD : diagonal (fun i : Basis => ((e i-e j : ℝ) : ℂ)) =
        (diagonal fun i : Basis => (e i : ℂ))-((e j : ℂ) • (1:Operator)) := by
      ext i l
      by_cases hl : i = l
      · subst l
        simp [Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_sub]
      · simp [Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply,hl]
    rw [hD,map_sub,map_smul,hF,map_one,RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [heq]
  have hD : (diagonal fun i : Basis => ((e i-e j : ℝ) : ℂ)).PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨?_,by simp⟩
    simpa using sub_nonneg.mpr (hj i (Finset.mem_univ i))
  exact hD.mul_mul_conjTranspose_same (U : Operator)

theorem lowRankNPTTwo_scaled_inv_between {M : Operator} (hM : M.PosDef)
    {δ : ℝ} (hδ : 0 ≤ δ) (hL : (M-δ • (1:Operator)).PosSemidef) :
    (δ • M⁻¹).PosSemidef ∧ ((1:Operator)-δ • M⁻¹).PosSemidef := by
  refine ⟨hM.inv.posSemidef.smul hδ,?_⟩
  let S := CFC.sqrt M⁻¹
  have hS : S.PosSemidef := (CFC.sqrt_nonneg M⁻¹).posSemidef
  have hSS : S*S = M⁻¹ := by simpa only [S,pow_two] using CFC.sq_sqrt M⁻¹ hM.inv.posSemidef.nonneg
  have hSu : IsUnit S := isUnit_mul_self_iff.mp (hSS.symm ▸ hM.inv.isUnit)
  have hM' := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  have hSm : S*M*S = 1 := by
    have h : M*S*S=1 := by rw [Matrix.mul_assoc,hSS,hM']
    have hSi := (Matrix.isUnit_iff_isUnit_det _).mp hSu
    have hs := congrArg (fun Z : Operator => S*Z*S⁻¹) h
    rw [mul_one,Matrix.mul_nonsing_inv _ hSi] at hs
    calc
      S*M*S = (S*(M*S*S))*S⁻¹ := by
        rw [show S*(M*S*S)*S⁻¹ = ((S*M*S)*(S*S⁻¹)) by noncomm_ring,
          Matrix.mul_nonsing_inv _ hSi,mul_one]
      _ = 1 := hs
  have h := hL.conjTranspose_mul_mul_same S
  rw [hS.isHermitian.eq,Matrix.mul_sub, Matrix.sub_mul, hSm, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, hSS] at h
  exact h

#print axioms lowRankNPTTwo_lower_identity_of_posDef
#print axioms lowRankNPTTwo_scaled_inv_between


theorem lowRankNPTTwo_norm_le_four_of_between {M : Operator} (hM : M.PosSemidef)
    (hL : ((1:Operator)-M).PosSemidef) : ‖M‖ ≤ 4 := by
  have ht := (Complex.nonneg_iff.mp hL.trace_nonneg).1
  have ht0 := (Complex.nonneg_iff.mp hM.trace_nonneg).1
  rw [Matrix.trace_sub,Complex.sub_re, Matrix.trace_one, show Fintype.card Basis = 4 by decide] at ht
  have htr : M.trace.re ≤ 4 := by norm_num at ht; linarith
  have h₁ := lowRank_trace_mul_psd_le hM hM
  have hsq : (Mᴴ*M).trace.re = ∑ i : Basis, ∑ j : Basis, ‖M j i‖^2 := by
    simp only [Matrix.trace,Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.sq_norm]
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.normSq_apply]
    ring
  rw [hM.isHermitian.eq] at hsq
  rw [hsq] at h₁
  apply (Matrix.norm_le_iff (by norm_num : (0:ℝ) ≤ 4)).mpr
  intro i j
  have hi : ‖M i j‖^2 ≤ ∑ k : Basis, ‖M k j‖^2 :=
    Finset.single_le_sum (f := fun k : Basis => ‖M k j‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have hj : (∑ k : Basis, ‖M k j‖^2) ≤ ∑ a : Basis, ∑ k : Basis, ‖M k a‖^2 :=
    Finset.single_le_sum (f := fun a : Basis => ∑ k : Basis, ‖M k a‖^2)
      (fun a _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
      (Finset.mem_univ j)
  have h2 := hi.trans (hj.trans h₁)
  nlinarith only [h2,htr,ht0,norm_nonneg (M i j)]

theorem lowRankNPTTwo_matrix_norm_mul (A B : Operator) :
    ‖A*B‖ ≤ 4*‖A‖*‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity : 0 ≤ 4*‖A‖*‖B‖)).mpr
  intro i j
  rw [Matrix.mul_apply]
  exact (norm_sum_le _ _).trans (by
    have hk : ∀ k : Basis, ‖A i k * B k j‖ ≤ ‖A‖*‖B‖ := fun k => by
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    exact (Finset.sum_le_sum (fun k _ => hk k)).trans_eq (by
      simp [show Fintype.card Basis=4 by decide,mul_assoc]))

#print axioms lowRankNPTTwo_norm_le_four_of_between


theorem lowRankNPTTwo_weighted_resolvent_bound {A X : Operator}
    (hA : A.PosSemidef) (hX : X.PosDef) {δ : ℝ} (hδ : 0 < δ)
    (hXL : (X-δ • (1:Operator)).PosSemidef)
    {t u : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    ‖(t*u) • (logSegment (A+t • (X-A)) u)⁻¹‖ ≤ 4/δ := by
  let M := logSegment (A+t • (X-A)) u
  have hline : A+t • (X-A) = (1-t) • A + t • X := by module
  have hP : (A+t • (X-A)).PosDef := by
    rw [hline,add_comm]
    exact (hX.smul ht.1).add_posSemidef (hA.smul (sub_nonneg.mpr ht.2))
  have hM : M.PosDef := logSegment_posDef hP hu
  have hP2 : M-(t*u*δ) • (1:Operator) =
      (1-u) • (1:Operator) + (u*(1-t)) • A + (u*t) • (X-δ • (1:Operator)) := by
    dsimp [M,logSegment]
    rw [hline]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have hL : (M-(t*u*δ) • (1:Operator)).PosSemidef := by
    rw [hP2]
    exact (((Matrix.PosSemidef.one : (1:Operator).PosSemidef).smul (sub_nonneg.mpr hu.2)).add
      (hA.smul (mul_nonneg hu.1 (sub_nonneg.mpr ht.2)))).add
        (hXL.smul (mul_nonneg hu.1 ht.1.le))
  have h := lowRankNPTTwo_scaled_inv_between hM (mul_nonneg (mul_nonneg ht.1.le hu.1) hδ.le) hL
  have hN := lowRankNPTTwo_norm_le_four_of_between h.1 h.2
  rw [mul_comm (t*u) δ, ← smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hδ] at hN
  exact (le_div_iff₀ hδ).2 (by simpa only [mul_comm] using hN)

#print axioms lowRankNPTTwo_weighted_resolvent_bound


theorem lowRankNPTTwo_dLog_tendsto_augmented
    {ρ A X N P : Operator} (hA : A.PosSemidef) (hX : X.PosDef) (hN : N.PosDef)
    (hP : P.IsHermitian) (hPl : P*ρ=ρ) (hPr : ρ*P=ρ)
    (hproj : ∀ u ∈ Icc (0:ℝ) 1, (N-A)*((logSegment N u)⁻¹*P)=0) :
    Tendsto (fun t : ℝ => dLog (A+t • (X-A)) ρ) (𝓝[>] (0:ℝ)) (𝓝 (dLog N ρ)) := by
  let M := fun t : ℝ => A+t • (X-A)
  let R := fun t u : ℝ => (logSegment (M t) u)⁻¹
  let S := fun u : ℝ => (logSegment N u)⁻¹
  have hMP (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : (M t).PosDef := by
    have he : M t = t • X + (1-t) • A := by dsimp only [M]; module
    rw [he]
    exact (hX.smul ht.1).add_posSemidef (hA.smul (sub_nonneg.mpr ht.2))
  have htFilter : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    have ht1 : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin,ht1] with t h0 h1
    exact ⟨h0,h1.le⟩
  obtain ⟨δ,hδ,hXL⟩ := lowRankNPTTwo_lower_identity_of_posDef hX
  have hsCont : ContinuousOn (fun u => S u * P) (Icc (0:ℝ) 1) :=
    (continuousOn_logSegment_inv hN).mul continuousOn_const
  obtain ⟨u₀,hu₀,hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hsCont.norm
  let C := ‖S u₀ * P‖
  let B := C + (4*(4*(4/δ)*‖X-A‖))*C
  have hC : 0 ≤ C := norm_nonneg _
  have hB : 0 ≤ B := by positivity
  have hProjBound (t u : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
      ‖R t u * P‖ ≤ B := by
    have hEq : R t u*P = S u*P - ((t*u) • R t u)*(X-A)*(S u*P) :=
      lowRankNPTTwo_augmented_projected_resolvent
        (logSegment_isUnit (hMP t ht) hu) (logSegment_isUnit hN hu) (hproj u hu)
    have hW := lowRankNPTTwo_weighted_resolvent_bound hA hX hδ hXL ht hu
    have hs : ‖S u*P‖ ≤ C := hmax hu
    rw [hEq]
    calc
      _ ≤ ‖S u*P‖ + ‖((t*u) • R t u)*(X-A)*(S u*P)‖ := norm_sub_le _ _
      _ ≤ ‖S u*P‖ + 4*‖((t*u) • R t u)*(X-A)‖*‖S u*P‖ :=
        add_le_add_right (lowRankNPTTwo_matrix_norm_mul _ _) _
      _ ≤ B := by
        unfold B
        apply add_le_add hs
        apply mul_le_mul _ hs (norm_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (lowRankNPTTwo_matrix_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num)) (norm_nonneg _))
  let F := fun t u : ℝ => dLogIntegrand (M t) ρ u
  let F₀ := dLogIntegrand N ρ
  have hRt (t u : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
      (R t u).IsHermitian := (logSegment_posDef (hMP t ht) hu).inv.isHermitian
  have hRep (t u : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
      F t u = (R t u*P)*ρ*(R t u*P)ᴴ := by
    change R t u*ρ*R t u = _
    rw [Matrix.conjTranspose_mul,hP.eq,(hRt t u ht hu).eq,
      Matrix.mul_assoc (R t u) P ρ,hPl,
      ← Matrix.mul_assoc (R t u*ρ) P (R t u),Matrix.mul_assoc (R t u) ρ P,hPr]
  have hRep₀ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      F₀ u = (S u*P)*ρ*(S u*P)ᴴ := by
    change S u*ρ*S u = _
    rw [Matrix.conjTranspose_mul,hP.eq,(logSegment_posDef hN hu).inv.isHermitian.eq,
      Matrix.mul_assoc (S u) P ρ,hPl,
      ← Matrix.mul_assoc (S u*ρ) P (S u),Matrix.mul_assoc (S u) ρ P,hPr]
  have hProjLim (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun t => R t u * P) (𝓝[>] (0:ℝ)) (𝓝 (S u*P)) := by
    have hC0 : ContinuousAt (fun t : ℝ => logSegment (M t) u) 0 := by
      unfold M logSegment
      fun_prop
    have hRA : IsUnit (logSegment A u) := (logSegment_posDef_psd hA hu.1.le hu.2).isUnit
    have hdet : (logSegment (M 0) u).det ≠ 0 := by
      simpa [M] using ((Matrix.isUnit_iff_isUnit_det _).mp hRA).ne_zero
    have hInv : ContinuousAt Ring.inverse (logSegment (M 0) u).det := by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet
    have hC : ContinuousAt (fun t => R t u) 0 := (continuousAt_matrix_inv _ hInv).comp (f := fun t : ℝ => logSegment (M t) u) hC0
    have hC' : ContinuousAt (fun t : ℝ => ((t*u) • R t u)*(X-A)*(S u*P)) 0 :=
      (((continuous_id.mul continuous_const).continuousAt.smul hC).mul continuousAt_const).mul
        continuousAt_const
    have hL : Tendsto (fun t : ℝ => S u*P-((t*u) • R t u)*(X-A)*(S u*P))
        (𝓝[>] (0:ℝ)) (𝓝 (S u*P)) := by
      have hc' : ContinuousAt (fun t : ℝ => S u*P-((t*u) • R t u)*(X-A)*(S u*P)) 0 :=
        continuousAt_const.sub hC'
      have h := hc'.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa only [zero_mul,zero_smul,mul_zero,sub_zero] using h
    apply hL.congr'
    filter_upwards [htFilter] with t ht
    exact (lowRankNPTTwo_augmented_projected_resolvent
      (logSegment_isUnit (hMP t ht) ⟨hu.1.le,hu.2.le⟩) (logSegment_isUnit hN ⟨hu.1.le,hu.2.le⟩)
      (hproj u ⟨hu.1.le,hu.2.le⟩)).symm
  have hIntEntry (i j : Basis) : Tendsto (fun t : ℝ => ∫ u in (0:ℝ)..1, (F t u) i j)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ u in (0:ℝ)..1, (F₀ u) i j)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => 4*(4*B*‖ρ‖)*B)
    · filter_upwards [htFilter] with t ht
      have hc := continuousOn_logSegment_inv (hMP t ht)
      have hf : ContinuousOn (fun u => dLogIntegrand (M t) ρ u) (Icc (0:ℝ) 1) :=
        (hc.mul continuousOn_const).mul hc
      exact ((operatorEntry i j).continuous.comp_continuousOn hf).aestronglyMeasurable
        measurableSet_Icc |>.mono_measure (Measure.restrict_mono
          (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl)
    · filter_upwards [htFilter] with t ht
      apply Eventually.of_forall
      intro u hu
      rw [uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
      have hR := hProjBound t u ht hu'
      have hRH : ‖(R t u*P)ᴴ‖ ≤ B := by rwa [Matrix.norm_conjTranspose]
      rw [hRep t u ht hu']
      apply (Matrix.norm_entry_le_entrywise_sup_norm _).trans
      exact (lowRankNPTTwo_matrix_norm_mul _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left ((lowRankNPTTwo_matrix_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num))
            (norm_nonneg _))) (by norm_num))
        hRH (norm_nonneg _) (by positivity))
    · exact intervalIntegrable_const
    · filter_upwards [show ∀ᵐ u : ℝ, u ≠ 1 from ae_iff.mpr (by simpa using (measure_singleton (μ := (volume : Measure ℝ)) (1:ℝ)))] with u hu hu'
      rw [uIoc_of_le zero_le_one] at hu'
      have hi : u ∈ Ioo (0:ℝ) 1 := ⟨hu'.1,lt_of_le_of_ne hu'.2 hu⟩
      have hd := hProjLim u hi
      have hc : Continuous (Matrix.conjTranspose : Operator → Operator) :=
        continuous_matrix fun i j => continuous_star.comp (operatorEntry j i).continuous
      have hconst : Tendsto (fun _ : ℝ => ρ) (𝓝[>] (0:ℝ)) (𝓝 ρ) := tendsto_const_nhds
      have hh : Tendsto (fun t : ℝ => (R t u*P)*ρ*(R t u*P)ᴴ) (𝓝[>] (0:ℝ))
          (𝓝 ((S u*P)*ρ*(S u*P)ᴴ)) :=
        (hd.mul hconst).mul (hc.continuousAt.tendsto.comp hd)
      rw [← hRep₀ u ⟨hi.1.le,hi.2.le⟩] at hh
      have hG := hh.congr' (htFilter.mono fun t ht => (hRep t u ht ⟨hi.1.le,hi.2.le⟩).symm)
      exact (operatorEntry i j).continuous.continuousAt.tendsto.comp hG
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  have hEq0 : (dLog N ρ) i j = ∫ u in (0:ℝ)..1, (F₀ u) i j := by
    rw [dLog_integral hN]
    exact ((operatorEntry i j).intervalIntegral_comp_comm
      (dLogIntegrand_intervalIntegrable hN ρ)).symm
  rw [hEq0]
  apply (hIntEntry i j).congr'
  filter_upwards [htFilter] with t ht
  rw [dLog_integral (hMP t ht)]
  exact (operatorEntry i j).intervalIntegral_comp_comm
    (dLogIntegrand_intervalIntegrable (hMP t ht) ρ)

#print axioms lowRankNPTTwo_dLog_tendsto_augmented


theorem lowRankNPTTwo_entropy_support_of_augmented
    {ρ N P : Operator} {k x : Coord} {L : ℝ}
    (hρ : ρ.PosSemidef) (hk : k ∈ pptPauliDomain) (hx : x ∈ strictDomain pauliBasis)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k)
    (hN : N.PosDef) (hP : P.IsHermitian) (hPl : P*ρ=ρ) (hPr : ρ*P=ρ)
    (hproj : ∀ u ∈ Icc (0:ℝ) 1,
      (N-affineState pauliBasis k)*((logSegment N u)⁻¹*P)=0) :
    let G := dLog N ρ
    let A := affineState pauliBasis k
    let X := affineState pauliBasis x
    0 ≤ (G*(A-X)).trace.re ∧ (G*(A-X)).trace.re ≤ entropyObjective ρ x-L := by
  let G := dLog N ρ
  let A := affineState pauliBasis k
  let X := affineState pauliBasis x
  let F := fun t : ℝ => entropyObjective ρ (coordinateSegment k x t)
  let g := fun t : ℝ => if t=0 then L else F t
  let d := (G*(A-X)).trace.re
  have h0 : g 0 = L := by simp [g]
  have hi : Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) :=
    inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1)))
  have hFid : F = fun t : ℝ => -traceLog ρ (A+t • (X-A)) := by
    funext t
    change -traceLog ρ (affineState pauliBasis (coordinateSegment k x t)) = _
    rw [affineState_coordinateSegment]
  have hmem (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :=
    lowRankNPTTwo_strict_segment_of_boundary hk hx ht.1 ht.2.le
  have hpd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (A+t • (X-A)).PosDef := by
    have h := positiveDefinite_iff_matrix.mp (hmem t ht).1
    rwa [affineState_coordinateSegment] at h
  have hdiff (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : DifferentiableAt ℝ g t := by
    have hC : Continuous (fun t : ℝ => A+t • (X-A)) := by fun_prop
    have hh : DifferentiableAt ℝ F t := by
      rw [hFid]
      let H := fun s : ℝ => -traceLog ρ (A+t • (X-A)+s • (X-A))
      have hH : DifferentiableAt ℝ H 0 :=
        (hasDerivAt_traceLog (hpd t ht) ρ (X-A)).neg.differentiableAt
      have hdiff : DifferentiableAt ℝ (H ∘ fun s : ℝ => s-t) t :=
        (show DifferentiableAt ℝ H (t-t) by simpa using hH).comp (f := fun s : ℝ => s-t) t (differentiableAt_id.sub_const t)
      have he : (H ∘ fun s : ℝ => s-t) = fun s : ℝ => -traceLog ρ (A+s • (X-A)) := by
        funext s
        dsimp [H,Function.comp_def]
        rw [add_assoc,← add_smul,show t+(s-t)=s by ring]
      rwa [he] at hdiff
    apply hh.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht.1.ne'] with s hs
    exact if_neg hs
  have hobj (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : L ≤ g t := by
    rw [show g t = F t from if_neg ht.1.ne']
    have hPPT : coordinateSegment k x t ∈ pptPauliDomain := by
      rw [← closure_strictPauliDomain]; exact subset_closure (hmem t ht)
    have hh : extendedEntropyObjective ρ k ≤ extendedEntropyObjective ρ (coordinateSegment k x t) :=
      hmin hPPT
    rw [hL,extendedEntropyObjective_strict hρ (hmem t ht).1] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have htop (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : g t ≤ (1-t)*L+t*g 1 := by
    rw [show g t=F t from if_neg ht.1.ne',show g 1=entropyObjective ρ x by simp [g,F,coordinateSegment]]
    exact lowRankNPTTwo_entropy_upper_on_segment hρ hk hx hL ht.1 ht.2.le
  have hCont : ContinuousWithinAt g (Ioo (0:ℝ) 1) 0 := by
    rw [ContinuousWithinAt,h0]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun t : ℝ => (1-t)*L+t*g 1) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 L) from
          by
            have hc : Continuous (fun t : ℝ => (1-t)*L+t*g 1) := by fun_prop
            simpa using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        ((show ∀ᶠ t : ℝ in 𝓝[Ioo (0:ℝ) 1] 0, t ∈ Ioo (0:ℝ) 1 from self_mem_nhdsWithin).mono hobj)
        ((show ∀ᶠ t : ℝ in 𝓝[Ioo (0:ℝ) 1] 0, t ∈ Ioo (0:ℝ) 1 from self_mem_nhdsWithin).mono htop)
  have hLim := lowRankNPTTwo_dLog_tendsto_augmented (positiveSemidefinite_iff_matrix.mp hk.1.1)
    (positiveDefinite_iff_matrix.mp hx.1) hN hP hPl hPr hproj
  have hLim' : Tendsto (deriv g) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    have hh := (((tracePairingCLM (X-A)).continuous.continuousAt.tendsto).comp hLim).neg
    have hh' : -(tracePairingCLM (X-A)) G = d := by
      unfold d
      rw [tracePairingCLM_apply,Matrix.trace_mul_comm,Matrix.mul_sub,Matrix.mul_sub,
        Matrix.trace_sub,Matrix.trace_sub,Complex.sub_re,Complex.sub_re,neg_sub]
    rw [hh'] at hh
    apply hh.congr'
    filter_upwards [hi] with t ht
    have hEq : F =ᶠ[𝓝 t] g := by
      filter_upwards [eventually_ne_nhds ht.1.ne'] with s hs
      exact (if_neg hs).symm
    rw [← hEq.deriv_eq,hFid,deriv_negTraceLog_line A ρ (X-A) (hpd t ht)]
    change -tracePairingCLM (X-A) (dLog (A+t • (X-A)) ρ) = _
    rw [dLog_pairing_symm (hpd t ht),tracePairingCLM_apply]
  have h := lowRankNPTTwo_endpoint_derivative_support h0 hCont
    (fun t ht => (hdiff t ht).differentiableWithinAt) hLim' hobj htop
  simpa [g,F,coordinateSegment,d] using h

#print axioms lowRankNPTTwo_entropy_support_of_augmented


noncomputable def lowRankNPTTwo_augmented (A : Operator) (hA : A.PosSemidef) : Operator :=
  A + (1-lowRankSupport hA)

theorem lowRankNPTTwo_augmented_posDef {A : Operator} (hA : A.PosSemidef) :
    (lowRankNPTTwo_augmented A hA).PosDef := by
  let F := lowRankSpectralMap hA
  let e := hA.isHermitian.eigenvalues
  let d := fun i : Basis => e i + (1-lowRankSupportWeight (e i))
  have hd (i : Basis) : 0 < d i := by
    by_cases hi : e i=0
    · simp [d,hi,lowRankSupportWeight]
    · simpa [d,hi,lowRankSupportWeight] using lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm hi)
  let E := Matrix.diagonal (fun i => (d i : ℂ))
  have hE : E.PosDef := Matrix.posDef_diagonal_iff.mpr fun i =>
    Complex.pos_iff.mpr ⟨by simpa using hd i,by simp⟩
  have he : E = (Matrix.diagonal fun i : Basis => (e i : ℂ)) +
      (1-Matrix.diagonal fun i : Basis => (lowRankSupportWeight (e i) : ℂ)) := by
    ext i j
    by_cases hj : i=j
    · subst j
      simp [E,d,Complex.ofReal_add,Complex.ofReal_sub]
    · simp [E,Matrix.diagonal_apply,Matrix.one_apply,hj]
  have hF : F E = lowRankNPTTwo_augmented A hA := by
    have hA' : F (diagonal fun i : Basis => (e i : ℂ)) = A :=
      hA.isHermitian.spectral_theorem.symm
    rw [he,map_add,map_sub,map_one,hA']
    rfl
  rw [← hF]
  change ((hA.isHermitian.eigenvectorUnitary : Operator)*E*
    (hA.isHermitian.eigenvectorUnitary : Operator)ᴴ).PosDef
  exact hE.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr Unitary.isUnit_coe)

theorem lowRankNPTTwo_augmented_projector_relation
    {A : Operator} (hA : A.PosSemidef) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (lowRankNPTTwo_augmented A hA-A) *
      ((logSegment (lowRankNPTTwo_augmented A hA) u)⁻¹*lowRankSupport hA)=0 := by
  let P := lowRankSupport hA
  let Q : Operator := 1-P
  let N := lowRankNPTTwo_augmented A hA
  let T := logSegment N u
  obtain ⟨hP,hPP,_⟩ := lowRank_support_projector_and_factor hA
  have hAQ : A*Q=0 := lowRankNPTTwo_matrix_kills_complement hA
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hQA : Q*A=0 := by
    simpa only [Matrix.conjTranspose_mul,hA.isHermitian.eq,hQ.eq,Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hAQ
  have hQP : Q*P = 0 := by
    change (1-P)*P=0
    rw [Matrix.sub_mul,one_mul,show P*P=P from hPP,sub_self]
  have hQT : Q*T=T*Q := by
    simp only [T,logSegment, Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
    congr 1
    congr 1
    change Q*(A+Q) = (A+Q)*Q
    simp only [Matrix.mul_add,Matrix.add_mul,hAQ,hQA,zero_add,add_zero]
  have hTu := (Matrix.isUnit_iff_isUnit_det _).mp
    (logSegment_isUnit (lowRankNPTTwo_augmented_posDef hA) hu)
  have hc : Q*T⁻¹=T⁻¹*Q := by
    calc
      _ = T⁻¹*(T*Q)*T⁻¹ := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hTu,one_mul]
      _ = _ := by rw [← hQT,Matrix.mul_assoc,Matrix.mul_assoc Q T T⁻¹,
        Matrix.mul_nonsing_inv _ hTu,mul_one]
  change (A+Q-A)*(T⁻¹*P)=0
  rw [add_sub_cancel_left,← Matrix.mul_assoc,hc,Matrix.mul_assoc,hQP,mul_zero]

theorem lowRankNPTTwo_entropy_support_general_finite
    {ρ : Operator} {k x : Coord} {L : ℝ}
    (hρ : ρ.PosSemidef) (hk : k ∈ pptPauliDomain) (hx : x ∈ strictDomain pauliBasis)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k) :
    let A := affineState pauliBasis k
    let X := affineState pauliBasis x
    let G := dLog (lowRankNPTTwo_augmented A (positiveSemidefinite_iff_matrix.mp hk.1.1)) ρ
    0 ≤ (G*(A-X)).trace.re ∧ (G*(A-X)).trace.re ≤ entropyObjective ρ x-L := by
  let A := affineState pauliBasis k
  let hA : A.PosSemidef := positiveSemidefinite_iff_matrix.mp hk.1.1
  let P := lowRankSupport hA
  obtain ⟨hP,_,_⟩ := lowRank_support_projector_and_factor hA
  have hz := lowRankNPTTwo_support_of_finite hρ hk hL
  change (1-P)*ρ=0 at hz
  have hl : P*ρ=ρ := by rwa [Matrix.sub_mul,one_mul,sub_eq_zero,eq_comm] at hz
  have hr : ρ*P=ρ := by
    have hp : P.IsHermitian := hP
    simpa only [Matrix.conjTranspose_mul,hρ.isHermitian.eq,hp.eq] using
      congrArg Matrix.conjTranspose hl
  exact lowRankNPTTwo_entropy_support_of_augmented hρ hk hx hL hmin
    (lowRankNPTTwo_augmented_posDef hA) hP hl hr (fun _ hu => lowRankNPTTwo_augmented_projector_relation hA hu)

#print axioms lowRankNPTTwo_entropy_support_general_finite


theorem lowRankNPTTwo_augmented_linear_PPT_max
    {ρ : Operator} {k : Coord} {L : ℝ}
    (hρ : ρ.PosSemidef) (hk : k ∈ pptPauliDomain)
    (hL : extendedEntropyObjective ρ k = (L : EReal))
    (hmin : IsMinOn (extendedEntropyObjective ρ) pptPauliDomain k) :
    let A := affineState pauliBasis k
    let G := dLog (lowRankNPTTwo_augmented A (positiveSemidefinite_iff_matrix.mp hk.1.1)) ρ
    ∀ x ∈ pptPauliDomain, (G * affineState pauliBasis x).trace.re ≤ (G*A).trace.re := by
  let A := affineState pauliBasis k
  let G := dLog (lowRankNPTTwo_augmented A (positiveSemidefinite_iff_matrix.mp hk.1.1)) ρ
  change ∀ x ∈ pptPauliDomain, (G * affineState pauliBasis x).trace.re ≤ (G*A).trace.re
  let S : Set Coord := {x | (G * affineState pauliBasis x).trace.re ≤ (G*A).trace.re}
  have hC : IsClosed S := isClosed_le (Complex.continuous_re.comp
    (continuous_const.mul (continuous_matrix (continuous_affineState_entry pauliBasis))).matrix_trace)
    continuous_const
  have hSS : strictDomain pauliBasis ⊆ S := by
    intro x hx
    have h := (lowRankNPTTwo_entropy_support_general_finite hρ hk hx hL hmin).1
    change 0 ≤ (G*(A-affineState pauliBasis x)).trace.re at h
    rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at h
    exact sub_nonneg.mp h
  intro x hx
  rw [← closure_strictPauliDomain] at hx
  exact hC.closure_subset_iff.mpr hSS hx

#print axioms lowRankNPTTwo_augmented_linear_PPT_max


noncomputable local instance : ENormedAddMonoid Operator :=
  inferInstanceAs (ENormedAddMonoid (Basis → Basis → ℂ))
noncomputable local instance : TopologicalSpace.PseudoMetrizableSpace Operator :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Basis → Basis → ℂ))

theorem lowRankNPTTwo_dLog_psd {N ρ : Operator} (hN : N.PosDef) (hρ : ρ.PosSemidef) :
    (dLog N ρ).PosSemidef := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.restrict_apply,Real.volume_Ioc]⟩
  let K : Set Operator := {W | W.PosSemidef}
  have hC : Convex ℝ K := by
    intro A hA B hB s t hs ht _
    exact (Matrix.PosSemidef.smul (show A.PosSemidef from hA) hs).add
      (Matrix.PosSemidef.smul (show B.PosSemidef from hB) ht)
  have hZ : IsClosed K := Matrix.posSemidef_is_closed
  have hAE : ∀ᵐ u ∂μ, dLogIntegrand N ρ u ∈ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with u hu
    have hR := (logSegment_posDef hN ⟨hu.1.le,hu.2⟩).inv
    simpa only [K,mem_setOf_eq,dLogIntegrand,hR.isHermitian.eq] using
      hρ.conjTranspose_mul_mul_same ((logSegment N u)⁻¹)
  have hI := dLogIntegrand_intervalIntegrable hN ρ
  rw [intervalIntegrable_iff, uIoc_of_le zero_le_one] at hI
  have h := hC.integral_mem hZ hAE hI
  rw [dLog_integral hN,intervalIntegral.integral_of_le zero_le_one]
  exact h

theorem lowRankNPTTwo_augmented_pairing_normalization
    {ρ : Operator} {k : Coord} {L : ℝ}
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) (hk : k ∈ pptPauliDomain)
    (hL : extendedEntropyObjective ρ k = (L : EReal)) :
    let A := affineState pauliBasis k
    let G := dLog (lowRankNPTTwo_augmented A (positiveSemidefinite_iff_matrix.mp hk.1.1)) ρ
    (G*A).trace.re = 1 := by
  let A := affineState pauliBasis k
  let hA : A.PosSemidef := positiveSemidefinite_iff_matrix.mp hk.1.1
  let P := lowRankSupport hA
  let N := lowRankNPTTwo_augmented A hA
  have hN := lowRankNPTTwo_augmented_posDef hA
  have hz := lowRankNPTTwo_support_of_finite hρ hk hL
  change (1-P)*ρ=0 at hz
  have hl : P*ρ=ρ := by rwa [Matrix.sub_mul,one_mul,sub_eq_zero,eq_comm] at hz
  let Q := N-A
  have hQ : (Q*dLog N ρ).trace.re = 0 := by
    rw [dLog_integral hN]
    change tracePairingCLM Q (∫ u in (0:ℝ)..1, dLogIntegrand N ρ u) = 0
    have hInt := (tracePairingCLM Q).intervalIntegral_comp_comm (dLogIntegrand_intervalIntegrable hN ρ)
    apply Eq.trans hInt.symm
    trans (∫ u in (0:ℝ)..1, (0:ℝ))
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      let R := (logSegment N u)⁻¹
      change (Q*(R*ρ*R)).trace.re = 0
      have h0 : Q*(R*P)=0 := lowRankNPTTwo_augmented_projector_relation hA hu
      have h : Q*R*ρ = 0 := by
        calc
          _ = (Q*(R*P))*ρ := by simp only [Matrix.mul_assoc,hl]
          _ = _ := by rw [h0,zero_mul]
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,zero_mul,Matrix.trace_zero,Complex.zero_re]
    · exact intervalIntegral.integral_zero
  have hG : (N*dLog N ρ).trace.re = 1 := by
    rw [dLog_pairing_symm hN,dLog_self_eq_identity hN,mul_one,hρtr,Complex.one_re]
  change ((dLog N ρ)*A).trace.re = 1
  rw [Matrix.trace_mul_comm]
  have H : A = N-Q := by dsimp [Q]; abel
  rw [H,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,hG,hQ,sub_zero]

#print axioms lowRankNPTTwo_dLog_psd
#print axioms lowRankNPTTwo_augmented_pairing_normalization


theorem lowRankNPTTwo_dLog_ker_subset {N ρ : Operator} (hN : N.PosDef) (hρ : ρ.PosSemidef) :
    LinearMap.ker (dLog N ρ).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  intro x hx
  change (dLog N ρ) *ᵥ x = 0 at hx
  change ρ *ᵥ x = 0
  by_contra hr
  let Q := Matrix.vecMulVec x (star x)
  have hQ : Q.PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
  have htrace (B : Operator) : (Q*B).trace = star x ⬝ᵥ (B*ᵥ x) := by
    rw [Matrix.trace_mul_comm,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  have hg : (Q*dLog N ρ).trace.re = 0 := by rw [htrace,hx,dotProduct_zero,Complex.zero_re]
  let f := fun u => (Q*dLogIntegrand N ρ u).trace.re
  have h0 : 0 < f 0 := by
    have hpos := hρ.dotProduct_mulVec_nonneg x
    have hz : star x ⬝ᵥ (ρ*ᵥ x) ≠ 0 :=
      fun e => hr ((hρ.dotProduct_mulVec_zero_iff).mp e)
    have hpos' : 0 < star x ⬝ᵥ (ρ*ᵥ x) := lt_of_le_of_ne hpos (Ne.symm hz)
    change 0 < (Q*((logSegment N 0)⁻¹*ρ*(logSegment N 0)⁻¹)).trace.re
    have hone : (1:Operator)⁻¹=1 := Matrix.inv_eq_right_inv (by simp)
    rw [show logSegment N 0 = 1 by simp [logSegment],hone,one_mul,mul_one,htrace]
    exact (Complex.pos_iff.mp hpos').1
  have hcont : ContinuousOn f (Icc (0:ℝ) 1) := by
    have hR := continuousOn_logSegment_inv hN
    exact (tracePairingCLM Q).continuous.comp_continuousOn ((hR.mul continuousOn_const).mul hR)
  have hpos : 0 < ∫ u in (0:ℝ)..1, f u := by
    apply intervalIntegral.integral_pos zero_lt_one hcont
    · intro u hu
      have hR := (logSegment_posDef hN ⟨hu.1.le,hu.2⟩).inv
      have hh : (dLogIntegrand N ρ u).PosSemidef := by
        simpa only [dLogIntegrand,hR.isHermitian.eq] using
          hρ.conjTranspose_mul_mul_same ((logSegment N u)⁻¹)
      exact (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hQ hh)).1
    · exact ⟨0,by norm_num,h0⟩
  have hEq : (Q*dLog N ρ).trace.re = ∫ u in (0:ℝ)..1, f u := by
    rw [dLog_integral hN]
    exact ((tracePairingCLM Q).intervalIntegral_comp_comm (dLogIntegrand_intervalIntegrable hN ρ)).symm
  exact (ne_of_gt hpos) (hEq.symm.trans hg)

theorem lowRankNPTTwo_dLog_rank_of_support_commutes {N ρ P : Operator}
    (hN : N.PosDef) (hρ : ρ.PosSemidef) (hPρ : ρ*P=ρ)
    (hR : ∀ u ∈ Icc (0:ℝ) 1,
      (logSegment N u)⁻¹*P=P*(logSegment N u)⁻¹)
    (hB : ∃ B : Operator, ρ*B=P) : (dLog N ρ).rank = ρ.rank := by
  obtain ⟨B,hB⟩ := hB
  have hGQ : dLog N ρ * P = dLog N ρ := by
    let L := ({
      toFun := fun A : Operator => A*P
      map_add' := fun A B => Matrix.add_mul A B P
      map_smul' := fun a A => Matrix.smul_mul a A P
      } : Operator →ₗ[ℝ] Operator).toContinuousLinearMap
    rw [dLog_integral hN]
    change L (∫ u in (0:ℝ)..1, dLogIntegrand N ρ u) = _
    have hi := (L.intervalIntegral_comp_comm (dLogIntegrand_intervalIntegrable hN ρ)).symm
    refine hi.trans ?_
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    let R := (logSegment N u)⁻¹
    change R*ρ*R*P = R*ρ*R
    rw [Matrix.mul_assoc (R*ρ) R P,hR u hu,← Matrix.mul_assoc (R*ρ) P R,
      Matrix.mul_assoc R ρ P,hPρ]
  have hrUpper : (dLog N ρ).rank ≤ ρ.rank := by
    have hf : dLog N ρ = ((dLog N ρ)*ρ)*B := by
      rw [Matrix.mul_assoc,hB,hGQ]
    calc
      _ = ((dLog N ρ)*ρ*B).rank := congrArg Matrix.rank hf
      _ ≤ ((dLog N ρ)*ρ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ ρ.rank := Matrix.rank_mul_le_right _ _
  have hs := Submodule.finrank_mono (lowRankNPTTwo_dLog_ker_subset hN hρ)
  have h₁ := (dLog N ρ).mulVecLin.finrank_range_add_finrank_ker
  have h₂ := ρ.mulVecLin.finrank_range_add_finrank_ker
  change (dLog N ρ).rank + _ = _ at h₁
  change ρ.rank + _ = _ at h₂
  omega

#print axioms lowRankNPTTwo_dLog_rank_of_support_commutes

end Vienna08
