module
public import Vienna08.DifferentialRelationSpecialization
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
open scoped BigOperators Differential
namespace Vienna08
variable {K E B T I : Type*} [Field K] [Field E] [CommRing B] [CommRing T]
  [Algebra K E] [Algebra E B] [Algebra E T] [Algebra K B] [Algebra K T]
  [IsScalarTower K E B] [IsScalarTower K E T]
  [Differential E] [Differential B] [DifferentialAlgebra E B]

/-- Finite-support reduction of polynomial specialization across a
differentially constant generating tuple. -/
theorem differential_polynomial_specialization
    (v : I → B) (w : I → T) (hv : ∀ i, (v i)′=0)
    (hc : ∀ a : E, a′=0 → a ∈ (algebraMap K E).range)
    (h : ∀ p : MvPolynomial I K,
      p.eval₂ (algebraMap K B) v=0 → p.eval₂ (algebraMap K T) w=0)
    (p : MvPolynomial I E)
    (hp : p.eval₂ (algebraMap E B) v=0) :
    p.eval₂ (algebraMap E T) w=0 := by
  classical
  let J := ↥p.support
  let V (j : J) := j.val.prod fun i n => v i ^ n
  let W (j : J) := j.val.prod fun i n => w i ^ n
  let a (j : J) := p.coeff j.val
  have hV (j : J) : (V j)′ = 0 := by
    change (∏ i ∈ j.val.support,v i ^ j.val i)′ = 0
    induction j.val.support using Finset.induction_on with
    | empty => simp
    | insert i s hi hs =>
      simp only [Finset.prod_insert hi,Derivation.leibniz,Derivation.leibniz_pow,hv,hs,
        smul_zero,add_zero,zero_add]
  have hconst (b : J → K) (hb : (fun i => algebraMap K E (b i)) ∈
      finiteRelationSubspace (E:=E) V) :
      (fun i => algebraMap K E (b i)) ∈ finiteRelationSubspace (E:=E) W := by
    let q : MvPolynomial I K := ∑ j : J, MvPolynomial.monomial j.val (b j)
    have hqb : q.eval₂ (algebraMap K B) v = 0 := by
      have hh := (mem_finiteRelationSubspace (E:=E)).mp hb
      change (MvPolynomial.eval₂Hom (algebraMap K B) v) q = 0
      simpa only [q,map_sum,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_monomial,
        ← IsScalarTower.algebraMap_apply] using hh
    have hqt := h q hqb
    apply (mem_finiteRelationSubspace (E:=E)).mpr
    change (MvPolynomial.eval₂Hom (algebraMap K T) w) q = 0 at hqt
    simpa only [q,map_sum,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_monomial,
      ← IsScalarTower.algebraMap_apply] using hqt
  have hsplit : ∑ j : J, MvPolynomial.monomial j.val (a j) = p := by
    change (∑ j : p.support, MvPolynomial.monomial j.val (p.coeff j.val)) = p
    refine (Finset.sum_coe_sort p.support (fun j => MvPolynomial.monomial j (p.coeff j))).trans ?_
    exact p.support_sum_monomial_coeff
  have ha : a ∈ finiteRelationSubspace (E:=E) V := by
    apply (mem_finiteRelationSubspace (E:=E)).mpr
    rw [← hsplit] at hp
    change (MvPolynomial.eval₂Hom (algebraMap E B) v) (∑ j : J, MvPolynomial.monomial j.val (a j)) = 0 at hp
    simpa only [map_sum,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_monomial,V] using hp
  have hW := differential_relation_specialization (K:=K) V W hV hc hconst ha
  rw [← hsplit]
  change (MvPolynomial.eval₂Hom (algebraMap E T) w) (∑ j : J, MvPolynomial.monomial j.val (a j)) = 0
  simpa only [map_sum,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_monomial,W] using
    (mem_finiteRelationSubspace (E:=E)).mp hW

#print axioms differential_polynomial_specialization
end Vienna08
