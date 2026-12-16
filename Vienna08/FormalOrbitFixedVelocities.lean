module
public import Vienna08.LaurentOrbitParameterDerivation
public import Vienna08.RelativeExactLogPair
public import Vienna08.ConstantFieldFixedAutomorphisms

@[expose] public section
open HahnSeries Differential
open scoped LaurentSeries PowerSeries RatFunc
namespace Vienna08
attribute [local instance 2000] Ring.toIntAlgebra

variable {K E : Type*} [Field K] [Field E] [CharZero E] [Algebra K E]
  [IsAlgClosed E] [IsAlgClosed K]

theorem laurentCoefficientMap_fixes_constant_series (σ : E ≃ₐ[K] E) (a : K⟦X⟧) :
    laurentCoefficientMap σ.toRingHom ((PowerSeries.map (algebraMap K E) a : E⟦X⟧) : E⸨X⸩) =
      ((PowerSeries.map (algebraMap K E) a : E⟦X⟧) : E⸨X⸩) := by
  rw [laurentCoefficientMap_powerSeries]
  congr 1
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map]
  exact σ.commutes (PowerSeries.coeff n a)

/-- Actual normalized first velocities of an algebraic logarithmic orbit
descend to the fixed coefficient field. The error may be any whole germ from
that field; it is not assumed constant in the orbit parameter. -/
theorem formalOrbit_velocities_in_constant_field
    {Y Z : E⟦X⟧} (hy0 : PowerSeries.constantCoeff Y ≠ 0)
    (hY : IsAlgebraic (RatFunc E) (Y : E⸨X⸩))
    (hZ : IsAlgebraic (RatFunc E) (Z : E⸨X⸩))
    (a : K⟦X⟧)
    (h : LaurentSeries.derivative E (Z : E⸨X⸩) -
      LaurentSeries.derivative E (Y : E⸨X⸩) / (Y : E⸨X⸩) =
      ((PowerSeries.map (algebraMap K E) a : E⟦X⟧) : E⸨X⸩)) :
    (∃ b : K, PowerSeries.coeff 1 Z = algebraMap K E b) ∧
    (∃ b : K, PowerSeries.coeff 1 Y / PowerSeries.constantCoeff Y = algebraMap K E b) := by
  letI : Differential E⸨X⸩ := ⟨laurentOrbitParameterDerivation E⟩
  have hy : (Y : E⸨X⸩) ≠ 0 := by
    intro he
    have h1 := congrArg (fun t : E⸨X⸩ => t.coeff 0) he
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,LaurentSeries.coeff_coe_powerSeries,coeff_zero,
      PowerSeries.coeff_zero_eq_constantCoeff] at h1
    exact hy0 h1
  have hc (b : E) : ((algebraMap E E⸨X⸩) b)′ = 0 := by
    rw [LaurentSeries.algebraMap_apply]
    exact laurentOrbitParameterDerivation_C b
  have hX : (((PowerSeries.X : E⟦X⟧) : E⸨X⸩))′ ≠ 0 := by
    change laurentOrbitParameterDerivation E ((PowerSeries.X : E⟦X⟧) : E⸨X⸩) ≠ 0
    rw [laurentOrbitParameterDerivation_X]
    exact one_ne_zero
  have hfixed (σ : E ≃ₐ[K] E) :
      σ (PowerSeries.coeff 1 Z) = PowerSeries.coeff 1 Z ∧
      σ (PowerSeries.coeff 1 Y / PowerSeries.constantCoeff Y) =
        PowerSeries.coeff 1 Y / PowerSeries.constantCoeff Y := by
    let e := laurentCoefficientEquiv σ.toRingEquiv
    have he (x : E⸨X⸩) (n : ℤ) : (e x).coeff n = σ (x.coeff n) := rfl
    have hcomm (x : E⸨X⸩) : e x′ = (e x)′ := laurentCoefficientMap_derivative σ.toRingHom x
    have hya : IsAlgebraic (RatFunc E) (e (Y : E⸨X⸩)) :=
      laurentCoefficientMap_isAlgebraic σ.toRingHom hY
    have hza : IsAlgebraic (RatFunc E) (e (Z : E⸨X⸩)) :=
      laurentCoefficientMap_isAlgebraic σ.toRingHom hZ
    obtain ⟨hz',hy'⟩ := relative_exact_log_pair_corrections hX hc hy h e hcomm
      (laurentCoefficientMap_fixes_constant_series σ a)
      (laurentOrbitParameter_ratFunc_to_adjoin (by simpa only [div_eq_mul_inv] using hya.mul hY.inv))
      (laurentOrbitParameter_ratFunc_to_adjoin (hza.sub hZ))
    have hz0 := laurentOrbitParameter_algebraic_constant hz'
    have hY0 := laurentOrbitParameter_algebraic_constant hy'
    constructor
    · have hh := congrArg (fun t : E⸨X⸩ => t.coeff (1 : ℤ)) hz0
      rw [coeff_sub,he,show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
        LaurentSeries.coeff_coe_powerSeries] at hh
      exact sub_eq_zero.mp (by simpa [HahnSeries.C] using hh)
    · let r := (e (Y : E⸨X⸩) / (Y : E⸨X⸩)).coeff 0
      have hmul : e (Y : E⸨X⸩) = HahnSeries.C r * (Y : E⸨X⸩) := by
        rw [← hY0,div_mul_cancel₀ _ hy]
      have hr (n : ℕ) : σ (PowerSeries.coeff n Y) = r * PowerSeries.coeff n Y := by
        have ht := congrArg (fun t : E⸨X⸩ => t.coeff (n : ℤ)) hmul
        simpa only [he,LaurentSeries.coeff_coe_powerSeries,
          C_mul_eq_smul,coeff_smul,smul_eq_mul] using ht
      have h0 : σ (PowerSeries.constantCoeff Y) = r * PowerSeries.constantCoeff Y := by
        simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hr 0
      have hr0 : r ≠ 0 := by
        intro he
        apply (map_ne_zero σ).mpr hy0
        simpa [he] using h0
      rw [map_div₀,hr,h0,mul_div_mul_left _ _ hr0]
  obtain ⟨u,hu⟩ := fixedBy_all_algebraEquiv_is_constant (K:=K) (fun σ => (hfixed σ).1)
  obtain ⟨v,hv⟩ := fixedBy_all_algebraEquiv_is_constant (K:=K) (fun σ => (hfixed σ).2)
  exact ⟨⟨u,hu.symm⟩,⟨v,hv.symm⟩⟩

#print axioms formalOrbit_velocities_in_constant_field
end Vienna08
