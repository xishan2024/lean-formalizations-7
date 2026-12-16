module
public import Vienna08.PolynomialLinearFlowStableEquations
public import Mathlib.Algebra.DualNumber

@[expose] public section
open scoped DualNumber BigOperators
namespace Vienna08

variable {K E J : Type*} [NontriviallyNormedField K] [Field E] [Algebra K E] [Fintype J]

/-- The first variation of a polynomial with coefficients in K, at a
K-point, is a single K-linear functional. It governs both ordinary
derivatives and points over dual numbers after any field extension. -/
theorem polynomial_firstVariation_coefficients (z : J → K) (p : MvPolynomial J K) :
    ∃ c : J → K,
      (∀ w : J → K, HasDerivAt (fun t : K => MvPolynomial.eval (fun i => z i+t*w i) p)
        (∑ i,c i*w i) 0) ∧
      (∀ w : J → E,
        (p.eval₂ ((algebraMap E E[ε]).comp (algebraMap K E))
          (fun i => (⟨algebraMap K E (z i),w i⟩ : E[ε]))).fst =
            algebraMap K E (MvPolynomial.eval z p) ∧
        (p.eval₂ ((algebraMap E E[ε]).comp (algebraMap K E))
          (fun i => (⟨algebraMap K E (z i),w i⟩ : E[ε]))).snd =
            ∑ i, algebraMap K E (c i)*w i) := by
  classical
  let e (w : J → E) := MvPolynomial.eval₂Hom ((algebraMap E E[ε]).comp (algebraMap K E))
    (fun i => (⟨algebraMap K E (z i),w i⟩ : E[ε]))
  change ∃ c : J → K, (∀ w : J → K, HasDerivAt (fun t : K => MvPolynomial.eval
    (fun i => z i+t*w i) p) (∑ i,c i*w i) 0) ∧
    (∀ w : J → E, (e w p).fst = algebraMap K E (MvPolynomial.eval z p) ∧
    (e w p).snd = ∑ i,algebraMap K E (c i)*w i)
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro w
      simpa using (hasDerivAt_const (x:=0) (c:=a))
    · intro w
      rw [show e w (MvPolynomial.C a) = algebraMap E E[ε] (algebraMap K E a) from
        MvPolynomial.eval₂_C _ _ _]
      simp
      exact ⟨rfl,rfl⟩
  | add p q hp hq =>
    obtain ⟨cp,hpc,hpd⟩ := hp
    obtain ⟨cq,hqc,hqd⟩ := hq
    refine ⟨fun i => cp i+cq i, ?_, ?_⟩
    · intro w
      have hh := (hpc w).add (hqc w)
      change HasDerivAt (fun t : K => MvPolynomial.eval (fun i => z i+t*w i) p +
        MvPolynomial.eval (fun i => z i+t*w i) q) _ 0 at hh
      simpa only [map_add,add_mul,Finset.sum_add_distrib] using hh
    · intro w
      obtain ⟨h₁,h₂⟩ := hpd w
      obtain ⟨h₃,h₄⟩ := hqd w
      simp only [map_add,TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,h₁,h₂,h₃,h₄,
        add_mul,Finset.sum_add_distrib]
      exact ⟨trivial,trivial⟩
  | mul_X p j hp =>
    obtain ⟨cp,hpc,hpd⟩ := hp
    let a := MvPolynomial.eval z p
    let c : J → K := fun i => cp i*z j + if i=j then a else 0
    refine ⟨c, ?_, ?_⟩
    · intro w
      have hj : HasDerivAt (fun t : K => z j+t*w j) (w j) 0 := by
        have hh := (hasDerivAt_const (x:=(0:K)) (c:=z j)).add ((hasDerivAt_id (0:K)).mul_const (w j))
        change HasDerivAt (fun t => z j+t*w j) (0+1*w j) 0 at hh
        simpa using hh
      have hc : (∑ i,c i*w i) = (∑ i,cp i*w i)*z j + a*w j := by
        simp only [c,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
          if_true,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hc]
      have hh := (hpc w).mul hj
      change HasDerivAt (fun t : K => MvPolynomial.eval (fun i => z i+t*w i) p * (z j+t*w j)) _ 0 at hh
      simpa only [a,map_mul,MvPolynomial.eval_X,zero_mul,add_zero] using hh
    · intro w
      obtain ⟨h₁,h₂⟩ := hpd w
      have hc : (∑ i,algebraMap K E (c i)*w i) =
          (∑ i,algebraMap K E (cp i)*w i) * algebraMap K E (z j) + algebraMap K E a*w j := by
        have hc' (i : J) : algebraMap K E (c i) =
            algebraMap K E (cp i) * algebraMap K E (z j) + if i=j then algebraMap K E a else 0 := by
          by_cases h : i=j <;> simp [c,h]
        simp only [hc',add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
          Finset.mem_univ,ite_true,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      have he : e w (MvPolynomial.X j) = (⟨algebraMap K E (z j),w j⟩ : E[ε]) :=
        MvPolynomial.eval₂_X _ _ _
      simp only [map_mul,he,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,TrivSqZeroExt.fst_mk,
        TrivSqZeroExt.snd_mk,h₁,h₂,MvPolynomial.eval_X,hc]
      constructor
      · change ((e w p).fst * algebraMap K E (z j)) = _
        rw [h₁]
      · change (e w p).fst * w j + (e w p).snd * algebraMap K E (z j) = _
        rw [h₁,h₂,add_comm]

#print axioms polynomial_firstVariation_coefficients
end Vienna08
