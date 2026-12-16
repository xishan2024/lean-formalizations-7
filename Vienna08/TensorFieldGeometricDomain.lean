module
public import Vienna08.AlgebraicallyClosedSpecialization
public import Vienna08.GeneratedCoordinateAutomorphism
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section
open scoped TensorProduct BigOperators
namespace Vienna08
set_option maxHeartbeats 1100000

/-- Two fields over an algebraically closed field have domain tensor
product. A common finite coordinate algebra can be specialized so that
one nonzero basis coefficient of each factor stays nonzero. -/
theorem tensorFields_isDomain_of_algClosed (K E C : Type*) [Field K] [IsAlgClosed K]
    [Field E] [Field C] [Algebra K E] [Algebra K C] : IsDomain (E ⊗[K] C) := by
  classical
  letI : NoZeroDivisors (E ⊗[K] C) := ⟨by
    intro x y hxy
    by_contra! hn
    let b := Module.Basis.ofVectorSpace K C
    let B := b.baseChange E
    let X := B.repr x
    let Y := B.repr y
    have hx : X ≠ 0 := fun h => hn.1 (B.repr.injective (h.trans (map_zero B.repr).symm))
    have hy : Y ≠ 0 := fun h => hn.2 (B.repr.injective (h.trans (map_zero B.repr).symm))
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr hy
    let J := ↥X.support ⊕ ↥Y.support
    let w : J → E := Sum.elim (fun k => X k.val) (fun k => Y k.val)
    let A := Algebra.adjoin K (Set.range w)
    let W (k : J) : A := ⟨w k, Algebra.subset_adjoin ⟨k,rfl⟩⟩
    have hsurj : Function.Surjective (MvPolynomial.aeval (R:=K) W) :=
      aeval_tuple_in_generated_ring_surjective A W rfl
    let Xi (k : ↥X.support) : A := W (Sum.inl k)
    let Yj (k : ↥Y.support) : A := W (Sum.inr k)
    let sx : A ⊗[K] C := ∑ k : ↥X.support, Xi k ⊗ₜ[K] b k.val
    let sy : A ⊗[K] C := ∑ k : ↥Y.support, Yj k ⊗ₜ[K] b k.val
    let T : A ⊗[K] C →ₐ[K] E ⊗[K] C := Algebra.TensorProduct.map A.val (AlgHom.id K C)
    have hT : Function.Injective T := by
      have ht : T.toLinearMap = A.val.toLinearMap.rTensor C := by apply TensorProduct.ext'; intro a c; rfl
      change Function.Injective T.toLinearMap
      rw [ht]
      exact Module.Flat.rTensor_preserves_injective_linearMap (M:=C) A.val.toLinearMap Subtype.val_injective
    have hTx : T sx = x := by
      have h := B.linearCombination_repr x
      rw [Finsupp.linearCombination_apply] at h
      change (∑ k ∈ X.support, X k • B k)=x at h
      rw [← h]
      simp only [sx,map_sum,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,T]
      calc
        _ = ∑ k ∈ X.support, X k ⊗ₜ[K] b k :=
          Finset.sum_coe_sort X.support (fun k => X k ⊗ₜ[K] b k)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k _
          change X k ⊗ₜ[K] b k = X k • b.baseChange E k
          rw [Module.Basis.baseChange_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    have hTy : T sy = y := by
      have h := B.linearCombination_repr y
      rw [Finsupp.linearCombination_apply] at h
      change (∑ k ∈ Y.support, Y k • B k)=y at h
      rw [← h]
      simp only [sy,map_sum,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,T]
      calc
        _ = ∑ k ∈ Y.support, Y k ⊗ₜ[K] b k :=
          Finset.sum_coe_sort Y.support (fun k => Y k ⊗ₜ[K] b k)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k _
          change Y k ⊗ₜ[K] b k = Y k • b.baseChange E k
          rw [Module.Basis.baseChange_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    have hzero : sx*sy=0 := hT (by rw [map_mul,hTx,hTy,hxy,map_zero])
    have hne : Xi ⟨i,hi⟩ * Yj ⟨j,hj⟩ ≠ 0 := by
      intro h
      have hh := congrArg A.val h
      change X i * Y j=0 at hh
      exact (mul_ne_zero (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hj)) hh
    obtain ⟨s,hs⟩ := algClosed_specialization_avoids W hsurj _ hne
    let u : A ⊗[K] C →ₐ[K] C := (Algebra.TensorProduct.lid K C).toAlgHom.comp
      (Algebra.TensorProduct.map s (AlgHom.id K C))
    have hux : u sx ≠ 0 := by
      intro h
      have hs' : s (Xi ⟨i,hi⟩) ≠ 0 := fun he => hs (by rw [map_mul,he,zero_mul])
      apply hs'
      have hh := congrArg (b.coord i) h
      simp only [u,sx,AlgHom.comp_apply,map_sum,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
        Algebra.TensorProduct.lid_tmul,map_smul,map_zero,Module.Basis.coord_apply] at hh
      rw [Finset.sum_eq_single_of_mem (⟨i,hi⟩ : ↥X.support) (Finset.mem_univ _)] at hh
      · simpa using hh
      · intro k hk hk'
        have hki : k.val≠i := fun h => hk' (Subtype.ext h)
        have hzero : b.repr (b k.val) i=0 := by simp [Module.Basis.repr_self,hki,Ne.symm hki]
        change b.repr (s (Xi k) • b k.val) i = 0
        rw [map_smul,Finsupp.smul_apply,hzero,smul_zero]
    have huy : u sy ≠ 0 := by
      intro h
      have hs' : s (Yj ⟨j,hj⟩) ≠ 0 := fun he => hs (by rw [map_mul,he,mul_zero])
      apply hs'
      have hh := congrArg (b.coord j) h
      simp only [u,sy,AlgHom.comp_apply,map_sum,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
        Algebra.TensorProduct.lid_tmul,map_smul,map_zero,Module.Basis.coord_apply] at hh
      rw [Finset.sum_eq_single_of_mem (⟨j,hj⟩ : ↥Y.support) (Finset.mem_univ _)] at hh
      · simpa using hh
      · intro k hk hk'
        have hkj : k.val≠j := fun h => hk' (Subtype.ext h)
        have hzero : b.repr (b k.val) j=0 := by simp [Module.Basis.repr_self,hkj,Ne.symm hkj]
        change b.repr (s (Yj k) • b k.val) j = 0
        rw [map_smul,Finsupp.smul_apply,hzero,smul_zero]
    exact (mul_ne_zero hux huy) (by rw [← map_mul,hzero,map_zero])⟩
  have hi : Function.Injective (Algebra.TensorProduct.includeRight : C →ₐ[K] E ⊗[K] C) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K E).injective
  letI : Nontrivial (E ⊗[K] C) := hi.nontrivial
  exact NoZeroDivisors.to_isDomain (E ⊗[K] C)

#print axioms tensorFields_isDomain_of_algClosed
end Vienna08
