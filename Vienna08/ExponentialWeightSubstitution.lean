module
public import Vienna08.HolomorphicExponentialIndependence
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section
open Finset
open scoped BigOperators RatFunc Differential
namespace Vienna08
set_option maxHeartbeats 1800000

/-- Grouping exponential terms by weight isolates the coefficient of
each distinct exponential. Any replacement constant on each weight
fiber consequently preserves the relation. -/
theorem exponential_weight_substitution {ι : Type*} (u : ℝ) (s : Finset ι)
    (w : ι → ℂ) (p : ι → RatFunc ℂ)
    (h : let T := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u) (realParameterGerm u)
      let e := evalTranscendentalRatFunc T (algebraicGerm_parameter_transcendental u)
      (∑ i ∈ s, e (p i)*holomorphicExpGerm u (w i))=0)
    (G : ℂ → RatFunc ℂ) :
    ∑ i ∈ s, p i * G (w i) = 0 := by
  classical
  let T := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u) (realParameterGerm u)
  let e := evalTranscendentalRatFunc T (algebraicGerm_parameter_transcendental u)
  let q (a : ℂ) := ∑ i ∈ s with w i=a, p i
  have hsum : (∑ a ∈ s.image w, e (q a)*holomorphicExpGerm u a)=
      ∑ i ∈ s, e (p i)*holomorphicExpGerm u (w i) := by
    calc
      _ = ∑ a ∈ s.image w, ∑ i ∈ s with w i=a, e (p i)*holomorphicExpGerm u (w i) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [show q a = _ from rfl,map_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to
        (fun i hi => Finset.mem_image_of_mem w hi) _
  have hq : ∀ a∈s.image w,q a=0 := by
    apply holomorphicExpGerms_rational_independent_finset u id (fun _ _ he => he) (s.image w) q
    exact hsum.trans h
  calc
    _ = ∑ a ∈ s.image w, ∑ i ∈ s with w i=a, p i*G (w i) :=
      (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem w hi) _).symm
    _ = ∑ a ∈ s.image w, q a*G a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show q a = _ from rfl,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [(Finset.mem_filter.mp hi).2]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [hq a ha,zero_mul]

theorem exponential_weight_substitution_of_fibers {ι : Type*} (u : ℝ) (s : Finset ι)
    (w : ι → ℂ) (p : ι → RatFunc ℂ)
    (h : let T := algebraMap (RealMeromorphicGerm u) (AlgebraicGermField u) (realParameterGerm u)
      let e := evalTranscendentalRatFunc T (algebraicGerm_parameter_transcendental u)
      (∑ i ∈ s, e (p i)*holomorphicExpGerm u (w i))=0)
    (g : ι → RatFunc ℂ)
    (hg : ∀ i∈s, ∀ j∈s, w i=w j → g i=g j) :
    ∑ i ∈ s, p i * g i = 0 := by
  classical
  let G (a : ℂ) := if ha : ∃ i∈s,w i=a then g ha.choose else 0
  have hG (i : ι) (hi : i∈s) : g i=G (w i) := by
    have he : ∃ j∈s,w j=w i := ⟨i,hi,rfl⟩
    dsimp only [G]
    rw [dif_pos he]
    exact hg i hi _ he.choose_spec.1 he.choose_spec.2.symm
  calc
    _ = ∑ i ∈ s,p i*G (w i) := Finset.sum_congr rfl fun i hi => by rw [hG i hi]
    _ = 0 := exponential_weight_substitution u s w p h G

end Vienna08
