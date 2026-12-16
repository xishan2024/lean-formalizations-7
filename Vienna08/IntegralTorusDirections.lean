module
public import Vienna08.ExponentialOrbitClosure
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Rat

@[expose] public section

open Set
open scoped BigOperators nonZeroDivisors

namespace Vienna08
set_option maxHeartbeats 2200000

theorem rational_family_common_integer_denominator {ι : Type*} [Fintype ι] (v : ι → ℚ) :
    ∃ d : ℤ, ∃ m : ι → ℤ, d≠0 ∧ ∀ i, (m i : ℚ)=(d:ℚ)*v i := by
  classical
  let M := (ℤ)⁰
  let d := IsLocalization.commonDenom M (Finset.univ : Finset ι) v
  let m (i : ι) := IsLocalization.integerMultiple M (Finset.univ : Finset ι) v
    ⟨i,Finset.mem_univ i⟩
  refine ⟨d,m,mem_nonZeroDivisors_iff_ne_zero.mp d.property,?_⟩
  intro i
  have h := IsLocalization.map_integerMultiple M (Finset.univ : Finset ι) v ⟨i,Finset.mem_univ i⟩
  change (m i : ℚ) = (d : ℤ) • v i at h
  simpa only [zsmul_eq_mul] using h

/-- A finite complex weight vector is a complex linear combination of
integral vectors annihilating every equality of its monomial weights.
This is the lattice span assertion needed for the diagonal part of the
Jordan one-parameter subgroup argument. -/
theorem exponential_weight_integral_directions {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    ∃ (J : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ))
      (b : Module.Basis.ofVectorSpaceIndex ℚ ℂ → ℂ)
      (v : Module.Basis.ofVectorSpaceIndex ℚ ℂ → ι → ℤ),
      (∀ i, a i=∑ j∈J,b j*(v j i:ℂ)) ∧
      (∀ j∈J, ∀ m n : ι →₀ ℕ, exponentialOrbitWeight a m=exponentialOrbitWeight a n →
        m.sum (fun i k => (k:ℤ)*v j i) = n.sum (fun i k => (k:ℤ)*v j i)) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  let J := (Finset.univ : Finset ι).biUnion (fun i => (B.repr (a i)).support)
  choose d v hd hv using fun j : Module.Basis.ofVectorSpaceIndex ℚ ℂ =>
    rational_family_common_integer_denominator (fun i => B.repr (a i) j)
  let b (j : Module.Basis.ofVectorSpaceIndex ℚ ℂ) := B j / (d j:ℂ)
  refine ⟨J,b,v,?_,?_⟩
  · intro i
    have he : a i = ∑ j ∈ J,(B.repr (a i) j) • B j := by
      calc
        _ = ∑ j∈(B.repr (a i)).support, (B.repr (a i) j) • B j := by
          simpa only [Finsupp.linearCombination_apply,Finsupp.sum] using (B.linearCombination_repr (a i)).symm
        _ = _ := by
          apply Finset.sum_subset
          · exact Finset.subset_biUnion_of_mem (s := (Finset.univ : Finset ι))
              (fun i => (B.repr (a i)).support) (Finset.mem_univ i)
          · intro j hj hn
            rw [Finsupp.notMem_support_iff.mp hn,zero_smul]
    rw [he]
    apply Finset.sum_congr rfl
    intro j hj
    have h : (v j i : ℂ)=(d j:ℂ)*(B.repr (a i) j : ℂ) := by exact_mod_cast hv j i
    dsimp only [b]
    rw [h,Algebra.smul_def]
    have hn : (d j : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hd j)
    field_simp [hn]
    change ((B.repr (a i) j : ℚ):ℂ)*B j = B j*((B.repr (a i) j:ℚ):ℂ)
    ring
  · intro j hj m n hmn
    have he := congrArg (fun z => B.repr z j) hmn
    have hmap (m : ι →₀ ℕ) :
        B.repr (exponentialOrbitWeight a m) j =
          m.sum (fun i k => (k:ℚ)*B.repr (a i) j) := by
      let P : ℂ →ₗ[ℚ] ℚ := (Finsupp.lapply j).comp B.repr.toLinearMap
      change P (exponentialOrbitWeight a m) = _
      unfold exponentialOrbitWeight Finsupp.sum
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have h : ((m i:ℕ):ℂ)*a i=(m i) • a i := by rw [nsmul_eq_mul]
      change P (((m i:ℕ):ℂ)*a i) = _
      rw [h,map_nsmul,nsmul_eq_mul]
      rfl
    rw [hmap m,hmap n] at he
    have hcast (m : ι →₀ ℕ) :
        ((m.sum (fun i k => (k:ℤ)*v j i) : ℤ):ℚ) =
          (d j:ℚ)*(m.sum (fun i k => (k:ℚ)*B.repr (a i) j)) := by
      unfold Finsupp.sum
      rw [Finset.mul_sum]
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      rw [hv]
      ring
    apply (Int.cast_injective (α:=ℚ))
    rw [hcast m,hcast n,he]

end Vienna08
