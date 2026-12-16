module
public import Vienna08.LowRankNPTTwoStrictComplement
public import Mathlib.Analysis.LocallyConvex.Separation
@[expose] public section
open Matrix Set Filter MeasureTheory
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace Vienna08
set_option maxRecDepth 4500
set_option maxHeartbeats 650000

def lowRankNPTTwo_decomposableCone : Set Operator :=
  {Z | ∃ B C : Operator, B.PosSemidef ∧ C.PosSemidef ∧ Z = C + partialTranspose B}

theorem lowRankNPTTwo_pt_add (X Y : Operator) :
    partialTranspose (X+Y) = partialTranspose X + partialTranspose Y := rfl

theorem lowRankNPTTwo_pt_smul (r : ℝ) (X : Operator) :
    partialTranspose (r • X) = r • partialTranspose X := rfl

theorem lowRankNPTTwo_decomposable_convex : Convex ℝ lowRankNPTTwo_decomposableCone := by
  rintro Y ⟨B,C,hB,hC,rfl⟩ Z ⟨D,E,hD,hE,rfl⟩ a b ha hb _
  refine ⟨a•B + b•D,a•C + b•E,(hB.smul ha).add (hD.smul hb),(hC.smul ha).add (hE.smul hb),?_⟩
  rw [lowRankNPTTwo_pt_add,lowRankNPTTwo_pt_smul,lowRankNPTTwo_pt_smul,smul_add,smul_add]
  abel

theorem lowRankNPTTwo_norm_le_trace_psd {A : Operator} (hA : A.PosSemidef) :
    ‖A‖ ≤ A.trace.re := by
  have ht := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  have h₁ := lowRank_trace_mul_psd_le hA hA
  have hsq : (Aᴴ*A).trace.re = ∑ i : Basis, ∑ j : Basis, ‖A j i‖^2 := by
    simp only [Matrix.trace,Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.sq_norm]
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
    ring
  rw [hA.isHermitian.eq] at hsq
  rw [hsq] at h₁
  apply (Matrix.norm_le_iff ht).mpr
  intro i j
  have hi : ‖A i j‖^2 ≤ ∑ k : Basis, ‖A k j‖^2 :=
    Finset.single_le_sum (f := fun k : Basis => ‖A k j‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have hj : (∑ k : Basis, ‖A k j‖^2) ≤ ∑ a : Basis, ∑ k : Basis, ‖A k a‖^2 :=
    Finset.single_le_sum (f := fun a : Basis => ∑ k : Basis, ‖A k a‖^2)
      (fun a _ => Finset.sum_nonneg (fun k _ => sq_nonneg _)) (Finset.mem_univ j)
  exact le_of_sq_le_sq (hi.trans (hj.trans (by simpa only [pow_two] using h₁))) ht

theorem lowRankNPTTwo_partialTranspose_continuous : Continuous partialTranspose :=
  continuous_matrix fun i j => (operatorEntry (i.1,j.2) (j.1,i.2)).continuous

noncomputable local instance : TopologicalSpace.PseudoMetrizableSpace Operator :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Basis → Basis → ℂ))

theorem lowRankNPTTwo_decomposable_closed : IsClosed lowRankNPTTwo_decomposableCone := by
  apply IsSeqClosed.isClosed
  intro z A hz hlim
  choose B C hB hC hBC using hz
  have hTrace : Continuous (fun Z : Operator => Z.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hT := hTrace.continuousAt.tendsto.comp hlim
  have hT' : ∀ᶠ n in atTop, (z n).trace.re < A.trace.re+1 :=
    hT.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hT'
  let R := max (A.trace.re+1) 0
  have hR (n : ℕ) (hn : n₀ ≤ n) :
      ‖B n‖ ≤ R ∧ ‖C n‖ ≤ R := by
    have hh := hn₀ n hn
    have hBt := (Complex.nonneg_iff.mp (hB n).trace_nonneg).1
    have hCt := (Complex.nonneg_iff.mp (hC n).trace_nonneg).1
    rw [hBC n, Matrix.trace_add, Complex.add_re] at hh
    change (C n).trace.re + (B n).trace.re < A.trace.re+1 at hh
    exact ⟨(lowRankNPTTwo_norm_le_trace_psd (hB n)).trans
      ((show (B n).trace.re ≤ A.trace.re+1 by linarith).trans (le_max_left _ _)),
      (lowRankNPTTwo_norm_le_trace_psd (hC n)).trans
      ((show (C n).trace.re ≤ A.trace.re+1 by linarith).trans (le_max_left _ _))⟩
  let T := Metric.closedBall (0:Operator) R ×ˢ Metric.closedBall (0:Operator) R
  have hTk : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have ht (n : ℕ) : (B (n+n₀),C (n+n₀)) ∈ T := by
    have hh := hR (n+n₀) (by omega)
    exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hh.1,
      by simpa only [Metric.mem_closedBall,dist_zero_right] using hh.2⟩
  obtain ⟨⟨b,c⟩,_,φ,hφ,hlim'⟩ := hTk.tendsto_subseq ht
  have hBl : Tendsto (fun n => B (φ n+n₀)) atTop (𝓝 b) :=
    continuous_fst.continuousAt.tendsto.comp hlim'
  have hCl : Tendsto (fun n => C (φ n+n₀)) atTop (𝓝 c) :=
    continuous_snd.continuousAt.tendsto.comp hlim'
  have hb : b.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hBl
    (Eventually.of_forall fun n => hB _)
  have hc : c.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hCl
    (Eventually.of_forall fun n => hC _)
  have hφ' : Tendsto (fun n : ℕ => φ n+n₀) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right ..) hφ.tendsto_atTop
  have hZA := hlim.comp hφ'
  have hZB := hCl.add (lowRankNPTTwo_partialTranspose_continuous.continuousAt.tendsto.comp hBl)
  have hE : Tendsto (fun n => z (φ n+n₀)) atTop (𝓝 (c + partialTranspose b)) :=
    hZB.congr' (Eventually.of_forall fun n => (hBC _).symm)
  exact ⟨b,c,hb,hc,tendsto_nhds_unique hZA hE⟩

#print axioms lowRankNPTTwo_decomposable_closed

theorem lowRankNPTTwo_linear_as_trace (f : Operator →L[ℝ] ℝ) :
    ∃ H : Operator, ∀ Z : Operator, (H*Z).trace.re = f Z := by
  let H : Operator := fun i j =>
    (f (Matrix.single j i (1:ℂ)) : ℂ) - Complex.I*(f (Matrix.single j i Complex.I) : ℂ)
  refine ⟨H,?_⟩
  intro Z
  have hlin (i j : Basis) :
      f (Matrix.single j i (Z j i)) =
        (Z j i).re*f (Matrix.single j i (1:ℂ)) +
        (Z j i).im*f (Matrix.single j i Complex.I) := by
    have he : Matrix.single j i (Z j i) =
        (Z j i).re • Matrix.single j i (1:ℂ) + (Z j i).im • Matrix.single j i Complex.I := by
      rw [Matrix.smul_single,Matrix.smul_single,← Matrix.single_add]
      congr 1
      apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
    rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hF : f Z = ∑ i : Basis, ∑ j : Basis, f (Matrix.single j i (Z j i)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
    simp only [map_sum]
    exact Finset.sum_comm
  rw [hF]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hlin]
  dsimp [H]
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_sub,add_zero]
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,one_mul,zero_add]
  ring

theorem lowRankNPTTwo_hermitian_linear_as_trace (f : Operator →L[ℝ] ℝ) :
    ∃ H : Operator, H.IsHermitian ∧ ∀ Z : Operator, Z.IsHermitian → (H*Z).trace.re = f Z := by
  obtain ⟨B,hB⟩ := lowRankNPTTwo_linear_as_trace f
  let H := (1/2 : ℝ) • (B+Bᴴ)
  have hH : H.IsHermitian := by
    exact (show (B+Bᴴ).IsHermitian by
      unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,add_comm]
      ).smul (IsSelfAdjoint.all (1/2 : ℝ))
  refine ⟨H,hH,?_⟩
  intro Z hZ
  have hz : (Bᴴ*Z).trace.re = (B*Z).trace.re := by
    calc
      _ = (Z*Bᴴ).trace.re := congrArg Complex.re (Matrix.trace_mul_comm _ _)
      _ = ((B*Z)ᴴ).trace.re := by rw [Matrix.conjTranspose_mul,hZ.eq]
      _ = _ := by rw [Matrix.trace_conjTranspose]; simp [Complex.star_def]
  simp only [H,Matrix.smul_mul,Matrix.add_mul,Matrix.trace_smul,Matrix.trace_add,
    Complex.real_smul,Complex.mul_re,Complex.re_ofReal_mul,Complex.add_re, hz, hB]
  norm_num
  <;> ring

theorem lowRankNPTTwo_trace_pairing_detects_psd {X : Operator} (hX : X.IsHermitian)
    (h : ∀ Y : Operator, Y.PosSemidef → 0 ≤ (X*Y).trace.re) :
    X.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hX
  intro x
  have he : (X*Matrix.vecMulVec x (star x)).trace =
      star x ⬝ᵥ (X*ᵥ x) := by rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  have h0 := h _ (Matrix.posSemidef_vecMulVec_self_star x)
  rw [he] at h0
  exact Complex.nonneg_iff.mpr ⟨h0,by
    let Y := Matrix.vecMulVec x (star x)
    have hY := (Matrix.posSemidef_vecMulVec_self_star x).isHermitian
    have hs : star ((X*Y).trace) = (X*Y).trace := by
      rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hX.eq,hY.eq,Matrix.trace_mul_comm]
    have hh := congrArg Complex.im hs
    rw [← he]
    change 0 = (X*Y).trace.im
    simp [Complex.star_def] at hh
    linarith⟩

#print axioms lowRankNPTTwo_trace_pairing_detects_psd


noncomputable local instance : LocallyConvexSpace ℝ Operator :=
  inferInstanceAs (LocallyConvexSpace ℝ (Basis → Basis → ℂ))

theorem lowRankNPTTwo_decomposable_of_ppt_nonneg
    {Z : Operator} (hZ : Z.IsHermitian)
    (h : ∀ A : Operator, A.PosSemidef → (partialTranspose A).PosSemidef →
      0 ≤ (Z*A).trace.re) : Z ∈ lowRankNPTTwo_decomposableCone := by
  by_contra hz
  obtain ⟨f,a,ha,hf⟩ := geometric_hahn_banach_point_closed
    lowRankNPTTwo_decomposable_convex lowRankNPTTwo_decomposable_closed hz
  have hzero : (0:Operator) ∈ lowRankNPTTwo_decomposableCone :=
    ⟨0,0,Matrix.PosSemidef.zero,Matrix.PosSemidef.zero,by
      simp [show partialTranspose (0:Operator) = 0 from rfl]⟩
  have ha0 : a < 0 := by simpa using hf 0 hzero
  have hf₀ (X : Operator) (hx : X ∈ lowRankNPTTwo_decomposableCone) : 0 ≤ f X := by
    by_contra! hn
    let r := (a-1)/f X
    have hr : 0 ≤ r := (div_pos_of_neg_of_neg (by linarith) hn).le
    obtain ⟨B,C,hB,hC,hX⟩ := hx
    have hS : r • X ∈ lowRankNPTTwo_decomposableCone := by
      refine ⟨r•B,r•C,hB.smul hr,hC.smul hr,?_⟩
      rw [hX,smul_add,lowRankNPTTwo_pt_smul]
    have hh := hf (r • X) hS
    rw [map_smul,smul_eq_mul,show r*f X=a-1 by exact div_mul_cancel₀ _ hn.ne] at hh
    linarith
  obtain ⟨X,hX,hpair⟩ := lowRankNPTTwo_hermitian_linear_as_trace f
  have hY (Y : Operator) (hy : Y.PosSemidef) : 0 ≤ (X*Y).trace.re := by
    rw [hpair _ hy.isHermitian]
    exact hf₀ _ ⟨0,Y,Matrix.PosSemidef.zero,hy,by
      simp [show partialTranspose (0:Operator) = 0 from rfl]⟩
  have hT (Y : Operator) (hy : Y.PosSemidef) : 0 ≤ (partialTranspose X*Y).trace.re := by
    rw [lowRankNPTTwo_trace_pt_selfAdjoint,hpair _ (hermitian_iff_matrix.mp
      (partialTranspose_preserves_hermitian (hermitian_iff_matrix.mpr hy.isHermitian)))]
    exact hf₀ _ ⟨Y,0,hy,Matrix.PosSemidef.zero,by simp⟩
  have hx := lowRankNPTTwo_trace_pairing_detects_psd hX hY
  have ht := lowRankNPTTwo_trace_pairing_detects_psd (hermitian_iff_matrix.mp
    (partialTranspose_preserves_hermitian (hermitian_iff_matrix.mpr hX))) hT
  have hh := h X hx ht
  rw [Matrix.trace_mul_comm,hpair _ hZ] at hh
  linarith

#print axioms lowRankNPTTwo_decomposable_of_ppt_nonneg

end Vienna08
