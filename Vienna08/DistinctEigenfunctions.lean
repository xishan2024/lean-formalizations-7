module
public import Vienna08.RationalInfinityLogObstruction

@[expose] public section

open Differential
open scoped BigOperators

namespace Vienna08
set_option maxHeartbeats 1800000

variable {B E ι : Type*} [Field B] [Field E] [Algebra B E]
variable [Differential B] [Differential E] [DifferentialAlgebra B E]

/-- Solutions of distinct exponential equations do not admit a finite
linear relation over a differential field in which the corresponding
nonzero differences are not logarithmic derivatives. -/
theorem distinct_differential_eigenfunctions_independent_finset
    (lam : ι → B) (f : ι → E)
    (hf : ∀ i, f i ≠ 0)
    (hD : ∀ i, (f i)′ = algebraMap B E (lam i) * f i)
    (hno : ∀ i j, i ≠ j → ∀ c : B, c ≠ 0 → Differential.logDeriv c ≠ lam j - lam i)
    (s : Finset ι) (a : ι → B)
    (h : ∑ i ∈ s, algebraMap B E (a i)*f i = 0) :
    ∀ i ∈ s, a i=0 := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    intro j hj
    by_contra hn
    let k := Differential.logDeriv (a j)+lam j
    let d (i : ι) := (a i)′ + (lam i-k)*a i
    have hd : d j=0 := by
      unfold d k Differential.logDeriv
      field_simp [hn]
      ring
    have hDer : ∑ i ∈ s, algebraMap B E ((a i)′+lam i*a i)*f i=0 := by
      have he := congrArg (Differential.deriv (R:=E)) h
      rw [map_sum,map_zero] at he
      have he' (i : ι) : (algebraMap B E (a i)*f i)′ =
           algebraMap B E ((a i)′+lam i*a i)*f i := by
        rw [Derivation.leibniz,DifferentialAlgebra.deriv_algebraMap,hD,smul_eq_mul,smul_eq_mul,
          map_add,map_mul]
        ring
      simpa only [he'] using he
    have hSum : ∑ i ∈ s, algebraMap B E (d i)*f i=0 := by
      have he (i : ι) : algebraMap B E (d i)*f i =
          algebraMap B E ((a i)′+lam i*a i)*f i -
            algebraMap B E k * (algebraMap B E (a i)*f i) := by
        simp only [d,map_add,map_sub,map_mul]
        ring
      simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,hDer,h,mul_zero,sub_zero]
    have hErase : ∑ i ∈ s.erase j, algebraMap B E (d i)*f i=0 := by
      have he := Finset.sum_erase_add _ (fun i => algebraMap B E (d i)*f i) hj
      simpa only [hd,map_zero,zero_mul,add_zero,hSum] using he
    have hOthers (i : ι) (his : i ∈ s) (hij : i≠j) : a i=0 := by
      have hmi : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij,his⟩
      have hi : d i=0 := ih (s.erase j) (Finset.erase_ssubset hj) d hErase i hmi
      by_contra hni
      apply hno i j hij (a i/a j) (div_ne_zero hni hn)
      have hd' : Differential.logDeriv (a i)=k-lam i := by
        unfold Differential.logDeriv
        apply (div_eq_iff hni).mpr
        change (a i)′+(lam i-k)*a i=0 at hi
        linear_combination hi
      rw [Differential.logDeriv_div _ _ hni hn,hd']
      unfold k
      ring
    have hterm : algebraMap B E (a j)*f j=0 := by
      rw [← h,Finset.sum_eq_single j]
      · intro i hi hij
        rw [hOthers i hi hij,map_zero,zero_mul]
      · exact fun hnj => (hnj hj).elim
    exact (mul_ne_zero ((map_ne_zero (algebraMap B E)).mpr hn) (hf j)) hterm

section Rational
open scoped RatFunc

variable {F H η : Type*} [Field F] [CharZero F] [Field H] [Algebra (RatFunc F) H] [Differential H]

/-- Exponential polynomials over rational functions with distinct
constant exponents are independent, in any compatible differential
extension realizing their nonzero exponential factors. -/
theorem rational_exponential_polynomial_independent
    (hDA : letI : Differential (RatFunc F) := ⟨rationalParamDerivation F⟩
      DifferentialAlgebra (RatFunc F) H)
    (lam : η → F) (hinj : Function.Injective lam) (f : η → H) (hf : ∀ i, f i ≠ 0)
    (hD : ∀ i, (f i)′ =
      algebraMap (RatFunc F) H (algebraMap F (RatFunc F) (lam i))*f i)
    (s : Finset η) (a : η → RatFunc F)
    (h : ∑ i ∈ s, algebraMap (RatFunc F) H (a i)*f i=0) :
    ∀ i ∈ s, a i=0 := by
  letI : Differential (RatFunc F) := ⟨rationalParamDerivation F⟩
  letI : DifferentialAlgebra (RatFunc F) H := hDA
  apply distinct_differential_eigenfunctions_independent_finset
    (fun i => algebraMap F (RatFunc F) (lam i)) f hf hD _ s a h
  intro i j hij c hc
  rw [← map_sub]
  have hn : lam j-lam i ≠ 0 := sub_ne_zero.mpr (fun he => hij (hinj he).symm)
  have h := rational_sum_logDerivs_ne_const c 1 (0:F) (lam j-lam i) hn
  change rationalParamDerivation F c / c ≠ algebraMap F (RatFunc F) (lam j-lam i)
  simpa only [map_zero,zero_mul,add_zero] using h

end Rational

end Vienna08

