module

public import Vienna08.PPTRegularization
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

@[expose] public section

open scoped BigOperators Topology
open Set Filter

namespace Vienna08

theorem expectation_smul_vector (A : Operator) (t : ℝ) (ψ : Basis → ℂ) :
    expectation A (t • ψ) = t ^ 2 * expectation A ψ := by
  unfold expectation
  have hs : (∑ i, ∑ j, star ((t • ψ) i) * A i j * (t • ψ) j) =
      (t : ℂ) ^ 2 * ∑ i, ∑ j, star (ψ i) * A i j * ψ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hs, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_re]

theorem positiveDefinite_of_unit_sphere {A : Operator} (hHermitian : hermitian A)
    (hUnit : ∀ ψ ∈ Metric.sphere (0 : Basis → ℂ) 1, 0 < expectation A ψ) :
    positiveDefinite A := by
  refine ⟨hHermitian, ?_⟩
  intro ψ hψ
  have hn : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have hnorm : ‖(‖ψ‖⁻¹ : ℝ) • ψ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have ht : (‖ψ‖⁻¹ : ℝ) • ψ ∈ Metric.sphere (0 : Basis → ℂ) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hnorm
  have hp := hUnit _ ht
  rw [expectation_smul_vector] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

theorem continuous_affineState_entry (B : Fin 15 → Operator) (i j : Basis) :
    Continuous (fun q => affineState B q i j) := by
  unfold affineState
  exact continuous_const.add (continuous_finsetSum _ fun k _ =>
    (Complex.continuous_ofReal.comp (continuous_apply k)).mul continuous_const)

theorem continuous_expectation_joint {W : Type*} [TopologicalSpace W]
    (A : W → Operator) (hA : ∀ i j, Continuous (fun q => A q i j)) :
    Continuous (fun p : W × (Basis → ℂ) => expectation (A p.1) p.2) := by
  unfold expectation
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (continuous_star.comp ((continuous_apply i).comp continuous_snd)).mul
    ((hA i j).comp continuous_fst) |>.mul ((continuous_apply j).comp continuous_snd)

set_option maxHeartbeats 2000000 in
theorem isOpen_positiveDefinite_family {W : Type*} [TopologicalSpace W]
    (A : W → Operator) (hA : ∀ i j, Continuous (fun q => A q i j))
    (hHer : ∀ q, hermitian (A q)) : IsOpen {q | positiveDefinite (A q)} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  change positiveDefinite (A q) at hq
  let sphere1 := Metric.sphere (0 : Basis → ℂ) 1
  let U : Set (W × (Basis → ℂ)) := {p | 0 < expectation (A p.1) p.2}
  have hOpen : IsOpen U := isOpen_lt continuous_const (continuous_expectation_joint A hA)
  have hsub : ({q} : Set W) ×ˢ sphere1 ⊆ U := by
    rintro ⟨x,ψ⟩ ⟨hx,hψ⟩
    have he : x = q := mem_singleton_iff.mp hx
    subst x
    have hn : ‖ψ‖ = 1 := by simpa only [sphere1, Metric.mem_sphere, dist_zero_right] using hψ
    change 0 < expectation (A q) ψ
    exact hq.2 ψ (by intro hz; rw [hz, norm_zero] at hn; norm_num at hn)
  obtain ⟨S,T,hS,_,hqS,hT,hST⟩ :=
    generalized_tube_lemma (s := ({q} : Set W)) (t := sphere1)
      isCompact_singleton (isCompact_sphere (0 : Basis → ℂ) (1 : ℝ)) hOpen hsub
  refine Filter.mem_of_superset (hS.mem_nhds (hqS (mem_singleton q))) ?_
  intro x hx
  refine positiveDefinite_of_unit_sphere (hHer x) ?_
  intro ψ hψ
  have hm : (x, ψ) ∈ U := hST (show (x, ψ) ∈ S ×ˢ T from ⟨hx, hT hψ⟩)
  exact hm

theorem strictPauliDomain_open : IsOpen (strictDomain pauliBasis) := by
  apply IsOpen.inter
  · exact isOpen_positiveDefinite_family (affineState pauliBasis)
      (continuous_affineState_entry pauliBasis) affinePauli_hermitian
  · exact isOpen_positiveDefinite_family (fun q => partialTranspose (affineState pauliBasis q))
      (fun _ _ => continuous_affineState_entry pauliBasis _ _)
      (fun q => partialTranspose_preserves_hermitian (affinePauli_hermitian q))

end Vienna08
