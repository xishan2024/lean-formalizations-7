module
public import Vienna08.PVFiniteExtensionArc
public import Vienna08.MinpolyFixedDerivationCoefficients
public import Vienna08.AlgebraicExtensionConstants

@[expose] public section
open Polynomial
open scoped PowerSeries LaurentSeries RatFunc Differential
namespace Vienna08

variable {K F L H : Type*} [Field K] [Field F] [Field L] [Field H]
  [CharZero F] [CharZero L] [CharZero H] [IsAlgClosed K] [IsAlgClosed F]
  [Algebra K F] [Algebra K H] [Algebra F L] [Algebra L H] [Algebra F H]
  [IsScalarTower K F H] [IsScalarTower F L H]
  [FiniteDimensional L H] [Algebra.IsSeparable L H]
  [Differential L] [Differential H] [DifferentialAlgebra L H]

/-- Exclusion survives a finite algebraic extension above the actual
matrix stage. It is enough that the relative derivations on L are spanned
by the explicit formal differential velocities. -/
theorem PV_finiteExtension_logPair_algebraic
    (hc : ∀ x : H, x′=0 → x ∈ (algebraMap K H).range)
    (hSpan : ∀ v : Derivation ℤ L L, (∀ a : F,v (algebraMap F L a)=0) →
      v ∈ Submodule.span L {d : Derivation ℤ L L | PVFormalDifferentialVelocity F d})
    {y z : H} (hy0 : y≠0) (h : z′=y′/y)
    (hzY : IsAlgebraic (Algebra.adjoin F ({y} : Set H)) z)
    (hyZ : IsAlgebraic (Algebra.adjoin F ({z} : Set H)) y) :
    IsAlgebraic F y ∧ IsAlgebraic F z := by
  have htransport (u v : H) (hu : IsAlgebraic F u)
      (hv : IsAlgebraic (Algebra.adjoin F ({u} : Set H)) v) : IsAlgebraic F v := by
    let T : IntermediateField F H := IntermediateField.adjoin F ({u} : Set H)
    letI : Algebra.IsAlgebraic F T := IntermediateField.isAlgebraic_adjoin_simple hu.isIntegral
    have hT : IsAlgebraic T v := IntermediateField.isAlgebraic_adjoin_iff.mpr hv
    exact hT.restrictScalars F
  have hyA : IsAlgebraic F y := by
    by_contra hy
    have hz : Transcendental F z := fun hz => hy (htransport z y hz hyZ)
    let S : Set (Derivation ℤ L L) := {d | PVFormalDifferentialVelocity F d}
    have hmin (n : ℕ) : IsAlgebraic F ((minpoly L y).coeff n) := by
      apply algebraic_of_relative_derivation_generators_vanish (S:=S) hSpan
      intro v hv
      obtain ⟨w,hw,hvw⟩ := PV_formalVelocity_extendFinite (H:=H) hv
      obtain ⟨a,ha,hF,hD,hA,hw⟩ := hw
      have hrel (b : F) : w (algebraMap F H b)=0 := by
        rw [← hw,hF]
        simp
      have hYW : a y*a y⁻¹=1 := by rw [← map_mul,mul_inv_cancel₀ hy0,map_one]
      have hYWD : formalCoefficientDerivation Differential.deriv (a z) =
          formalCoefficientDerivation Differential.deriv (a y) * a y⁻¹ + 0 := by
        rw [hD,hD,h,div_eq_mul_inv,map_mul,add_zero]
      have hw0 : w y=0 := (formalOrbit_infinitesimal_stationary (K:=K) Differential.deriv w
        hc hy hz hzY hyZ hrel hYW hYWD (by simp) (hA y) (hA z) (ha y) (hw y) (hw z)).1
      letI : Differential L := ⟨v⟩
      letI : Differential H := ⟨w⟩
      letI : DifferentialAlgebra L H := ⟨hvw⟩
      exact minpoly_coeff_deriv_zero_of_fixed (IsAlgebraic.of_finite L y) hw0 n
    let p := minpoly L y
    have hp : p.Monic := minpoly.monic (IsAlgebraic.of_finite L y).isIntegral
    have hpL : p ∈ Polynomial.lifts (algebraMap F L) := by
      apply (Polynomial.lifts_iff_coeff_lifts p).mpr
      intro n
      let T := IntermediateField.adjoin F ({p.coeff n} : Set L)
      letI : Algebra.IsAlgebraic F T := IntermediateField.isAlgebraic_adjoin_simple (hmin n).isIntegral
      have hT : T=⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic T
      have hh : p.coeff n ∈ T := IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
      rw [hT] at hh
      exact hh
    obtain ⟨q,hq⟩ := hpL
    change q.map (algebraMap F L) = p at hq
    apply hy
    refine ⟨q,?_ ,?_⟩
    · intro hq0
      rw [hq0,Polynomial.map_zero] at hq
      exact hp.ne_zero hq.symm
    · have he : aeval y p = 0 := minpoly.aeval L y
      rw [← hq,aeval_def,Polynomial.eval₂_map,← IsScalarTower.algebraMap_eq F L H] at he
      exact he
  exact ⟨hyA,htransport y z hyA hzY⟩

#print axioms PV_finiteExtension_logPair_algebraic
end Vienna08
