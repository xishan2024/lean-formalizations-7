module
public import Vienna08.MatrixPolynomialOrbitClosure
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section
open Filter Polynomial Matrix NormedSpace
open scoped BigOperators Topology
namespace Vienna08
set_option maxHeartbeats 2400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def nilpotentExpPolynomial (N : Matrix ι ι ℂ) (m : ℕ) : Matrix ι ι ℂ[X] :=
  fun i j => ∑ k ∈ Finset.range m, C (((k.factorial:ℂ)⁻¹)*(N^k) i j)*X^k

theorem nilpotentExpPolynomial_evaluation (N : Matrix ι ι ℂ) {m : ℕ} (hN : N^m=0) (t : ℂ) :
    (nilpotentExpPolynomial N m).map (eval t) = exp (t • N) := by
  rw [exp_eq_tsum ℂ]
  have htail (k : ℕ) (hk : k ∉ Finset.range m) :
      ((k.factorial:ℂ)⁻¹) • (t • N)^k = 0 := by
    rw [_root_.smul_pow,pow_eq_zero_of_le (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hk)) hN,
      smul_zero,smul_zero]
  change _ = ∑' k : ℕ, ((k.factorial:ℂ)⁻¹) • (t • N)^k
  rw [tsum_eq_sum htail]
  ext i j
  simp only [nilpotentExpPolynomial,Matrix.map_apply,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,
    Matrix.sum_apply,Matrix.smul_apply,_root_.smul_pow,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem diagonal_nilpotent_exp_split (a : ι → ℂ) (N : Matrix ι ι ℂ)
    (h : Commute (diagonal a) N) {m : ℕ} (hN : N^m=0) (t : ℂ) :
    exp (t • (diagonal a+N)) =
      diagonal (fun i => Complex.exp (a i*t)) * (nilpotentExpPolynomial N m).map (eval t) := by
  rw [smul_add, Matrix.exp_add_of_commute _ _ ((h.smul_left t).smul_right t),
    nilpotentExpPolynomial_evaluation N hN]
  rw [← diagonal_smul,Matrix.exp_diagonal]
  have he : (exp (t • a) : ι → ℂ) = fun i => Complex.exp (a i*t) := by
    rw [Pi.exp_def]
    funext i
    rw [Complex.exp_eq_exp_ℂ]
    simp [Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]

theorem nilpotent_additive_orbit_group_law (N : Matrix ι ι ℂ) (s t : ℂ) :
    exp ((s+t) • N)=exp (s • N)*exp (t • N) := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl N).smul_left s).smul_right t)]

theorem diagonal_integral_orbit_group_law (v : ι → ℤ) (p q : ℂˣ) :
    diagonal (fun i => (↑((p*q)^(v i)) : ℂ)) =
      diagonal (fun i => (↑(p^(v i)) : ℂ))*diagonal (fun i => (↑(q^(v i)) : ℂ)) := by
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_zpow,Units.val_mul]

/-- For a given commuting diagonal/nilpotent decomposition, verify the
two algebraic types of orbit directions against every defining
polynomial equation. The hypothesis is the actual exponential path in
the polynomial zero set; no existential claim about a PV group is made. -/
theorem split_matrix_exponential_polynomial_membership
    (P : MvPolynomial (ι × ι) ℂ) (a : ι → ℂ) (N : Matrix ι ι ℂ)
    (hc : Commute (diagonal a) N) {m : ℕ} (hN : N^m=0) (u : ℝ)
    (h : ∀ᶠ t in 𝓝[≠] (u:ℂ), MvPolynomial.eval
      (fun i : ι×ι => exp (t • (diagonal a+N)) i.1 i.2) P=0) :
    (∀ t : ℂ, MvPolynomial.eval (fun i : ι×ι => exp (t • N) i.1 i.2) P=0) ∧
    ∃ (J : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ))
      (b : Module.Basis.ofVectorSpaceIndex ℚ ℂ → ℂ)
      (v : Module.Basis.ofVectorSpaceIndex ℚ ℂ → ι → ℤ),
      (∀ i, a i=∑ j∈J,b j*(v j i:ℂ)) ∧
      (∀ j∈J, ∀ q : ℂˣ, MvPolynomial.eval
        (fun i : ι×ι => diagonal (fun k => (↑(q^(v j k)) : ℂ)) i.1 i.2) P=0) := by
  let A := nilpotentExpPolynomial N m
  have he : ∀ᶠ t in 𝓝[≠] (u:ℂ),
      MvPolynomial.eval (fun i : ι×ι =>
        (diagonal (fun j => Complex.exp (a j*t))*A.map (Polynomial.eval t)) i.1 i.2) P=0 := by
    simpa only [diagonal_nilpotent_exp_split a N hc hN,A] using h
  refine ⟨?_,?_⟩
  · intro t
    have ht := matrixPolynomialOrbit_additive P A u a he t
    simpa only [A,nilpotentExpPolynomial_evaluation N hN] using ht
  · obtain ⟨J,b,v,ha,hv⟩ := matrixPolynomialOrbit_multiplicative P A u a he
    refine ⟨J,b,v,ha,?_⟩
    intro j hj q
    have hh := hv j hj q
    rw [show A.map (Polynomial.eval 0)=1 by
      rw [show A=nilpotentExpPolynomial N m from rfl,nilpotentExpPolynomial_evaluation N hN,zero_smul,exp_zero],
      mul_one] at hh
    exact hh

end Vienna08
