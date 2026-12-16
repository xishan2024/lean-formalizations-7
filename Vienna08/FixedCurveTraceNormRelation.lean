module
public import Vienna08.FixedCurveConcreteBaseChange
public import Vienna08.FixedCurveTwoPoleObstruction
public import Vienna08.RelativeSeparableTraceDescent
public import Vienna08.CommutingLogDeriv

@[expose] public section
open Polynomial
open scoped TensorProduct Differential
namespace Vienna08

variable {K F C B E : Type*} [Field K] [Field F] [Field C] [Field B] [Field E]
  [CharZero K] [CharZero F] [CharZero B] [IsAlgClosed K] [IsAlgClosed F]
  [Algebra K F] [Algebra K C] [Algebra F B] [Algebra B E] [Algebra F E] [Algebra K B]
  [Algebra K E] [IsScalarTower K F B] [IsScalarTower K B E] [IsScalarTower F B E]
  [Algebra (F ⊗[K] C) B] [IsFractionRing (F ⊗[K] C) B] [IsScalarTower F (F ⊗[K] C) B]
  [Differential B] [Differential E] [DifferentialAlgebra B E] [FiniteDimensional B E]

theorem isAlgebraic_mem_range_of_algClosed {F E : Type*} [Field F] [Field E] [IsAlgClosed F]
    [Algebra F E] {x : E} (h : IsAlgebraic F x) : x ∈ (algebraMap F E).range := by
  let T := IntermediateField.adjoin F ({x} : Set E)
  letI : Algebra.IsAlgebraic F T := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  have hT : T=⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic T
  have hx : x ∈ T := IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  rw [hT] at hx
  exact hx

/-- Trace/norm, semilinear descent and the genuine scalar-extension
field provide one nonzero relation over the fixed curve's constants
for affine/power normalizations of the original logarithmic pair. -/
theorem fixedCurve_traceNorm_normalized_relation
    (t : B) (ht : t′≠0) (hT : (algebraMap B E t)′≠0)
    (hAB : ∀ x : B, IsAlgebraic (Algebra.adjoin F ({t} : Set B)) x)
    (hAE : ∀ x : E, IsAlgebraic (Algebra.adjoin F ({algebraMap B E t} : Set E)) x)
    (hF : ∀ c : F, (algebraMap F B c)′=0)
    (hσD : ∀ (σ : F ≃ₐ[K] F) (x : B),
      fixedCurve_fractionAutomorphism (C:=C) σ x′ = (fixedCurve_fractionAutomorphism (C:=C) σ x)′)
    (hσK : ∀ (σ : F ≃ₐ[K] F) (c : K),
      fixedCurve_fractionAutomorphism (C:=C) σ (algebraMap K B c)=algebraMap K B c)
    (hCB : ∀ k : K,
      algebraMap (F ⊗[K] C) B ((Algebra.TensorProduct.includeRight : C →ₐ[K] F ⊗[K] C)
        (algebraMap K C k))=algebraMap K B k)
    (t₀ : C) (hC : ∀ x : C, IsAlgebraic (Algebra.adjoin K ({t₀} : Set C)) x)
    {y z : E} (hy : y≠0) {c₀ : K}
    (h : z′-Differential.logDeriv y=algebraMap K E c₀) :
    let m := Module.finrank B E
    ∃ (b c : F) (p : (Polynomial K)[X]), c≠0 ∧ p≠0 ∧
      p.eval₂ (Polynomial.aeval (algebraMap F E c*y^m)).toRingHom
        ((m:E)*z+algebraMap F E b)=0 := by
  let A := F ⊗[K] C
  let m := Module.finrank B E
  let j := algebraMap B E
  let f := algebraMap F B
  let g := algebraMap F E
  let n := Algebra.norm B y
  let q := Algebra.trace B E z
  let s (σ : F ≃ₐ[K] F) : B ≃+* B := fixedCurve_fractionAutomorphism (C:=C) σ
  have hn : n≠0 := Algebra.norm_ne_zero_iff.mpr hy
  have hh : z′-Differential.logDeriv y=j (algebraMap K B c₀) := by
    simpa only [j,← IsScalarTower.algebraMap_apply K B E] using h
  have tr := separable_trace_norm_relative_identity hy hh
  have hzAff (σ : F ≃ₐ[K] F) :
      ∃ a : F,s σ q=q+algebraMap A B (algebraMap F A a) := by
    have hs : s σ ((m:B)*algebraMap K B c₀)=(m:B)*algebraMap K B c₀ := by
      rw [map_mul,map_natCast,hσK]
    have cor := relative_exact_log_automorphism_corrections ht hAB hF hn tr (s σ) (hσD σ) hs
    obtain ⟨a,ha⟩ := isAlgebraic_mem_range_of_algClosed cor.1
    refine ⟨a,?_⟩
    rw [← IsScalarTower.algebraMap_apply F A B,ha]
    ring
  have hyAff (σ : F ≃ₐ[K] F) :
      ∃ a : F,s σ n=algebraMap A B (algebraMap F A a)*n := by
    have hs : s σ ((m:B)*algebraMap K B c₀)=(m:B)*algebraMap K B c₀ := by
      rw [map_mul,map_natCast,hσK]
    have cor := relative_exact_log_automorphism_corrections ht hAB hF hn tr (s σ) (hσD σ) hs
    obtain ⟨a,ha⟩ := isAlgebraic_mem_range_of_algClosed cor.2
    refine ⟨a,?_⟩
    rw [← IsScalarTower.algebraMap_apply F A B,ha,div_mul_cancel₀ _ hn]
  obtain ⟨u,v,hv,⟨zc,hzc⟩,⟨yc,hyc⟩⟩ := fixedCurve_fraction_normalize_pair (C:=C) q n hn hzAff hyAff
  have hFE (a : F) : (g a)′=0 := by
    rw [IsScalarTower.algebraMap_apply F B E,deriv_algebraMap,hF,map_zero]
  obtain ⟨hca,hcb⟩ := separable_trace_norm_corrections_algebraic hT hAE hFE hy hh
  obtain ⟨d,hd⟩ := isAlgebraic_mem_range_of_algClosed hca
  obtain ⟨r,hr⟩ := isAlgebraic_mem_range_of_algClosed hcb
  have hnr : j n≠0 := (map_ne_zero j).mpr hn
  have hyr : y^m=g r*j n := (div_eq_iff hnr).mp hr.symm
  have hr0 : r≠0 := by
    intro hzero
    rw [hzero,map_zero,zero_mul] at hyr
    exact pow_ne_zero m hy hyr
  let k : C →+* E := j.comp ((algebraMap A B).comp
    (Algebra.TensorProduct.includeRight : C →ₐ[K] F ⊗[K] C).toRingHom)
  have hk (x : K) : k (algebraMap K C x) = algebraMap K E x := by
    change j (algebraMap A B ((Algebra.TensorProduct.includeRight : C →ₐ[K] F ⊗[K] C)
      (algebraMap K C x))) = _
    rw [hCB,← IsScalarTower.algebraMap_apply K B E]
  have hZ : k zc=(m:E)*z+g (-d-u) := by
    change j _ = _
    rw [hzc,← IsScalarTower.algebraMap_apply F A B,map_sub,← IsScalarTower.algebraMap_apply F B E]
    change j q-g u=(m:E)*z+g (-d-u)
    change g d=(m:E)*z-j q at hd
    rw [map_sub,map_neg,hd]
    ring
  have hY : k yc=g (v/r)*y^m := by
    change j _ = _
    rw [hyc,← IsScalarTower.algebraMap_apply F A B,map_mul,← IsScalarTower.algebraMap_apply F B E]
    change g v*j n=g (v/r)*y^m
    rw [hyr,map_div₀]
    have hgr : g r≠0 := (map_ne_zero g).mpr hr0
    field_simp
  obtain ⟨p,hp,he⟩ := fixedCurve_pair_bivariate_relation (K:=K) t₀ hC yc zc
  have hq := congrArg k he
  rw [Polynomial.hom_eval₂,map_zero,hZ] at hq
  have hcomp : k.comp (Polynomial.aeval (R:=K) yc).toRingHom =
      (Polynomial.aeval (R:=K) (g (v/r)*y^m)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simpa using hk c
    · simpa using hY
  rw [hcomp] at hq
  exact ⟨-d-u,v/r,p,div_ne_zero hv hr0,hp,hq⟩

#print axioms fixedCurve_traceNorm_normalized_relation
end Vienna08
