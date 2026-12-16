module
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.RingTheory.Derivation.DifferentialRing
public import Mathlib.Algebra.Field.Basic

@[expose] public section

open Filter
open scoped Topology

namespace Vienna08

def IsMeromorphicGerm (a : ℝ) (g : Germ (𝓝[≠] a) ℝ) : Prop :=
  ∃ f : ℝ → ℝ, MeromorphicAt f a ∧ (f : Germ (𝓝[≠] a) ℝ) = g

theorem isMeromorphicGerm_coe (a : ℝ) (f : ℝ → ℝ) :
    IsMeromorphicGerm a f ↔ MeromorphicAt f a := by
  constructor
  · rintro ⟨g,hg,h⟩
    exact (MeromorphicAt.meromorphicAt_congr (Germ.coe_eq.mp h)).mp hg
  · exact fun h => ⟨f,h,rfl⟩

/-- Real meromorphic functions identified on a punctured neighborhood, so
poles are allowed and nonzero germs have multiplicative inverses. -/
def realMeromorphicGerms (a : ℝ) : Subring (Germ (𝓝[≠] a) ℝ) where
  carrier := {g | IsMeromorphicGerm a g}
  zero_mem' := ⟨0,MeromorphicAt.const 0 a,rfl⟩
  one_mem' := ⟨1,MeromorphicAt.const 1 a,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,hf.add hg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f*g,hf.mul hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨-f,hf.neg,rfl⟩

abbrev RealMeromorphicGerm (a : ℝ) := ↥(realMeromorphicGerms a)

def meromorphicGerm {a : ℝ} (f : ℝ → ℝ) (hf : MeromorphicAt f a) :
    RealMeromorphicGerm a := ⟨f,⟨f,hf,rfl⟩⟩

theorem meromorphicGerm_eq_iff {a : ℝ} {f g : ℝ → ℝ}
    (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    meromorphicGerm f hf = meromorphicGerm g hg ↔ f =ᶠ[𝓝[≠] a] g := by
  rw [Subtype.ext_iff]
  exact Germ.coe_eq

theorem meromorphicGerm_unit_or_zero {a : ℝ} (v : RealMeromorphicGerm a) :
    IsUnit v ∨ v = 0 := by
  obtain ⟨f,hf,he⟩ := v.property
  have hv : meromorphicGerm f hf = v := Subtype.ext he
  subst v
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hz|hnz
  · right
    exact Subtype.ext (Germ.coe_eq.mpr hz)
  · left
    have e : meromorphicGerm f hf * meromorphicGerm f⁻¹ hf.inv = 1 := by
      apply Subtype.ext
      change ((f*f⁻¹ : ℝ → ℝ) : Germ (𝓝[≠] a) ℝ) = ((1 : ℝ → ℝ) : Germ (𝓝[≠] a) ℝ)
      apply Germ.coe_eq.mpr
      filter_upwards [hnz] with x hx
      exact mul_inv_cancel₀ hx
    refine ⟨⟨meromorphicGerm f hf, meromorphicGerm f⁻¹ hf.inv, e, ?_⟩, rfl⟩
    rwa [mul_comm]

noncomputable instance (a : ℝ) : Field (RealMeromorphicGerm a) :=
  Field.ofIsUnitOrEqZero meromorphicGerm_unit_or_zero

noncomputable def meromorphicGermDeriv {a : ℝ} (v : RealMeromorphicGerm a) :
    RealMeromorphicGerm a := by
  let d := Germ.map' (l := 𝓝[≠] a) (lc := 𝓝[≠] a) (deriv : (ℝ → ℝ) → ℝ → ℝ) (fun _ _ h => h.nhdsNE_deriv)
  refine ⟨d v.val,?_⟩
  obtain ⟨f,hf,he⟩ := v.property
  exact ⟨deriv f,hf.deriv,by rw [← he]; rfl⟩

theorem meromorphicGermDeriv_rep {a : ℝ} {f : ℝ → ℝ} (hf : MeromorphicAt f a) :
    meromorphicGermDeriv (meromorphicGerm f hf) = meromorphicGerm (deriv f) hf.deriv := rfl

theorem meromorphicGerm_induction {a : ℝ} (v : RealMeromorphicGerm a)
    {P : RealMeromorphicGerm a → Prop}
    (h : ∀ f hf, P (meromorphicGerm f hf)) : P v := by
  obtain ⟨f,hf,he⟩ := v.property
  have hv : meromorphicGerm f hf = v := Subtype.ext he
  rw [← hv]
  exact h f hf

theorem meromorphicGermDeriv_add {a : ℝ} (v w : RealMeromorphicGerm a) :
    meromorphicGermDeriv (v+w) = meromorphicGermDeriv v + meromorphicGermDeriv w := by
  induction v using meromorphicGerm_induction with
  | h f hf =>
    induction w using meromorphicGerm_induction with
    | h g hg =>
      change meromorphicGerm (deriv (f+g)) (hf.add hg).deriv =
        meromorphicGerm (deriv f + deriv g) (hf.deriv.add hg.deriv)
      rw [meromorphicGerm_eq_iff]
      filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with x hfx hgx
      exact deriv_add hfx.differentiableAt hgx.differentiableAt

theorem meromorphicGermDeriv_mul {a : ℝ} (v w : RealMeromorphicGerm a) :
    meromorphicGermDeriv (v*w) = v * meromorphicGermDeriv w + w * meromorphicGermDeriv v := by
  induction v using meromorphicGerm_induction with
  | h f hf =>
    induction w using meromorphicGerm_induction with
    | h g hg =>
      change meromorphicGerm (deriv (f*g)) (hf.mul hg).deriv =
        meromorphicGerm (f*deriv g + g*deriv f) ((hf.mul hg.deriv).add (hg.mul hf.deriv))
      rw [meromorphicGerm_eq_iff]
      filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with x hfx hgx
      simpa [mul_comm,add_comm,add_left_comm] using deriv_mul hfx.differentiableAt hgx.differentiableAt

noncomputable instance (a : ℝ) : Differential (RealMeromorphicGerm a) :=
  ⟨Derivation.mk'
    ({ toFun := meromorphicGermDeriv
       map_zero' := by
         change meromorphicGerm (deriv (0 : ℝ → ℝ)) (MeromorphicAt.const 0 a).deriv = 0
         apply Subtype.ext
         change ((deriv (0 : ℝ → ℝ) : ℝ → ℝ) : Germ (𝓝[≠] a) ℝ) = 0
         simp [show (0 : ℝ → ℝ) = fun _ => 0 from rfl]
         rfl
       map_add' := meromorphicGermDeriv_add } :
           RealMeromorphicGerm a →+ RealMeromorphicGerm a).toIntLinearMap
    (fun v w => by
      change meromorphicGermDeriv (v*w) = v * meromorphicGermDeriv w + w * meromorphicGermDeriv v
      exact meromorphicGermDeriv_mul v w)⟩

end Vienna08
