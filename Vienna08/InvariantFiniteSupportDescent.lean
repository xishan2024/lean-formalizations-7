module
public import Vienna08.ConstantFieldFixedAutomorphisms
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section
namespace Vienna08

variable {K F J : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsAlgClosed F]

/-- A nonzero semilinearly invariant subspace with a fixed basis has a
nonzero vector whose coefficients lie in the fixed scalar field.
A vector with minimum support can be normalized in a nonzero coordinate;
subtracting its translate would otherwise strictly reduce its support. -/
theorem invariantFiniteSupport_has_fixed_vector
    (S : Submodule F (J →₀ F))
    (hS : ∀ σ : F ≃ₐ[K] F, ∀ x ∈ S, Finsupp.mapRange σ (map_zero σ) x ∈ S)
    (h0 : ∃ x ∈ S, x≠0) :
    ∃ x ∈ S, x≠0 ∧ ∀ j, x j ∈ (algebraMap K F).range := by
  classical
  have hE : ∃ n : ℕ, ∃ x ∈ S, x≠0 ∧ x.support.card=n := by
    obtain ⟨x,hx,hx0⟩ := h0
    exact ⟨_,x,hx,hx0,rfl⟩
  obtain ⟨x,hx,hx0,hxN⟩ := Nat.find_spec hE
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hx0
  have hi0 : x i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let z : J →₀ F := (x i)⁻¹ • x
  have hzS : z ∈ S := S.smul_mem _ hx
  have hzs : z.support = x.support := Finsupp.support_smul_eq (inv_ne_zero hi0)
  have hzi : z i=1 := by simp [z,Finsupp.smul_apply,smul_eq_mul,hi0]
  have hz0 : z≠0 := fun h => one_ne_zero (hzi.symm.trans (by rw [h]; rfl))
  refine ⟨z,hzS,hz0,fun j => ?_⟩
  apply fixedBy_all_algebraEquiv_is_constant
  intro σ
  let w := Finsupp.mapRange σ (map_zero σ) z
  have hwS : w∈S := hS σ z hzS
  have hws : w.support=z.support := Finsupp.support_mapRange_of_injective (map_zero σ) z σ.injective
  have hwi : w i=1 := by simp [w,hzi]
  have hEq : w=z := by
    by_contra hne
    have hsub : (w-z).support ⊆ z.support.erase i := by
      intro k hk
      have hneq := Finsupp.mem_support_iff.mp hk
      rw [Finset.mem_erase]
      constructor
      · intro e
        subst k
        exact hneq (by simp [Finsupp.sub_apply,hwi,hzi])
      · by_contra h
        have h₁ := Finsupp.notMem_support_iff.mp h
        have h₂ := Finsupp.notMem_support_iff.mp (hws.symm ▸ h)
        exact hneq (by simp [Finsupp.sub_apply,h₁,h₂])
    have hsmall : (w-z).support.card < Nat.find hE := by
      rw [← hxN,← hzs]
      exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem (hzs.symm ▸ hi))
    have hmore := Nat.find_min' hE ⟨w-z,S.sub_mem hwS hzS,sub_ne_zero.mpr hne,rfl⟩
    exact (not_lt_of_ge hmore) hsmall
  exact DFunLike.congr_fun hEq j

#print axioms invariantFiniteSupport_has_fixed_vector
end Vienna08
