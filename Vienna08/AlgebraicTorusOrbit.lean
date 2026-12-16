module
public import Vienna08.IntegralTorusDirections

@[expose] public section

open Polynomial Filter
open scoped Topology BigOperators
namespace Vienna08
set_option maxHeartbeats 1600000

theorem orbitCharacter_unit_zpow {ι : Type*} (q : ℂˣ) (v : ι → ℤ) (m : ι →₀ ℕ) :
    orbitCharacter (fun i => (↑(q^(v i)) : ℂ)) m =
      (↑(q^(m.sum (fun i k => (k:ℤ)*v i))) : ℂ) := by
  classical
  unfold orbitCharacter Finsupp.prod Finsupp.sum
  have he (s : Finset ι) : (∏ i∈s,(↑(q^(v i)) : ℂ)^m i) =
      (↑(q^(∑ i∈s,(m i:ℤ)*v i)) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add,Units.val_mul]
      congr 1
      norm_cast
      rw [← zpow_natCast,← zpow_mul,Int.mul_comm]
  exact he _

theorem polynomial_exp_orbit_additive_substitution {ι : Type*}
    (u : ℝ) (Q : MvPolynomial ι ℂ[X]) (a : ι → ℂ)
    (h : ∀ᶠ t in 𝓝[≠] (u:ℂ), Q.eval₂ (evalRingHom t) (fun i => Complex.exp (a i*t))=0)
    (t : ℂ) :
    Q.eval₂ (evalRingHom t) (fun _ => 1)=0 := by
  apply polynomial_exponential_orbit_closure u Q a _ h _ t
  intro m n _
  simp [orbitCharacter,Finsupp.prod]

theorem polynomial_exp_orbit_multiplicative_substitution {ι : Type*} [Fintype ι]
    (u : ℝ) (Q : MvPolynomial ι ℂ[X]) (a : ι → ℂ)
    (h : ∀ᶠ t in 𝓝[≠] (u:ℂ), Q.eval₂ (evalRingHom t) (fun i => Complex.exp (a i*t))=0) :
    ∃ (J : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ))
      (b : Module.Basis.ofVectorSpaceIndex ℚ ℂ → ℂ)
      (v : Module.Basis.ofVectorSpaceIndex ℚ ℂ → ι → ℤ),
      (∀ i, a i=∑ j∈J,b j*(v j i:ℂ)) ∧
      (∀ j∈J, ∀ q : ℂˣ, Q.eval₂ (evalRingHom 0) (fun i => (↑(q^(v j i)) : ℂ))=0) := by
  obtain ⟨J,b,v,hv,hr⟩ := exponential_weight_integral_directions a
  refine ⟨J,b,v,hv,?_⟩
  intro j hj q
  apply polynomial_exponential_orbit_closure u Q a _ h _ 0
  intro m n he
  rw [orbitCharacter_unit_zpow,orbitCharacter_unit_zpow,hr j hj m n he]

end Vienna08
