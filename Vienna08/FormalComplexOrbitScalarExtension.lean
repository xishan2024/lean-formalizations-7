module
public import Vienna08.FormalTorusMatrixOrbit
public import Vienna08.FormalNilpotentMatrixOrbit
public import Vienna08.FormalRationalMatrixOrbit
public import Vienna08.FormalDifferentialOrbitLift

@[expose] public section
open Matrix Polynomial
open scoped PowerSeries Differential LaurentSeries
namespace Vienna08

variable {E I : Type*} [Field E] [Algebra ℂ E] [Fintype I] [DecidableEq I]

/-- Substitution in a complex formal matrix orbit may be extended to
a larger field entry by entry, with the original orbit equations. -/
theorem formal_complexOrbit_scalarExtension
    (W : Matrix I I ℂ⟦X⟧) (p : MvPolynomial (I×I) ℂ)
    (h : p.eval₂ PowerSeries.C (fun k : I×I => W k.1 k.2)=0) :
    p.eval₂ ((PowerSeries.C : E →+* E⟦X⟧).comp (algebraMap ℂ E))
      (fun k : I×I => (W.map (PowerSeries.map (algebraMap ℂ E))) k.1 k.2)=0 := by
  let f := PowerSeries.map (algebraMap ℂ E)
  have hh := MvPolynomial.hom_eval₂ p (PowerSeries.C : ℂ →+* ℂ⟦X⟧) f
    (fun k : I×I => W k.1 k.2)
  rw [h,map_zero] at hh
  have hf : f.comp (PowerSeries.C : ℂ →+* ℂ⟦X⟧) =
      (PowerSeries.C : E →+* E⟦X⟧).comp (algebraMap ℂ E) :=
    RingHom.ext fun c => PowerSeries.map_C _ c
  rw [hf] at hh
  exact hh.symm

theorem formal_complexOrbit_constCoeff (W : Matrix I I ℂ⟦X⟧) :
    formalMatrixConst (W.map (PowerSeries.map (algebraMap ℂ E))) =
      (formalMatrixConst W).map (algebraMap ℂ E) := by
  apply Matrix.ext
  intro i j
  change PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℂ E) (W i j)) =
    algebraMap ℂ E (PowerSeries.constantCoeff (W i j))
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.coeff_map _ 0 _

theorem formal_complexOrbit_firstCoeff (W : Matrix I I ℂ⟦X⟧) :
    formalMatrixFirst (W.map (PowerSeries.map (algebraMap ℂ E))) =
      (formalMatrixFirst W).map (algebraMap ℂ E) :=
  Matrix.ext (fun _ _ => PowerSeries.coeff_map _ 1 _)

theorem formal_complexOrbit_differential_consts [Differential E]
    (hc : ∀ a : ℂ, (algebraMap ℂ E a)′=0) (W : Matrix I I ℂ⟦X⟧) (i j : I) :
    formalCoefficientDerivation Differential.deriv ((W.map (PowerSeries.map (algebraMap ℂ E))) i j) = 0 := by
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (formalCoefficientDerivation Differential.deriv
    (PowerSeries.map (algebraMap ℂ E) (W i j))) = 0
  rw [coeff_formalCoefficientDerivation,PowerSeries.coeff_map,hc]

theorem formal_complexTorus_scalarExtension_rational (P Q : Matrix I I ℂ) (v : I → ℤ) :
    formalMatrixRational ((formalTorusMatrixOrbit P Q v).map (PowerSeries.map (algebraMap ℂ E))) := by
  let f := (PowerSeries.map (algebraMap ℂ E))
  have hPQ (M : Matrix I I ℂ) : (M.map PowerSeries.C).map f =
      (M.map (algebraMap ℂ E)).map PowerSeries.C :=
    Matrix.ext (fun i j => PowerSeries.map_C _ _)
  have hU : Units.map f.toMonoidHom (formal_torus_parameter ℂ) = formal_torus_parameter E := by
    apply Units.ext
    change f (formal_torus_parameter ℂ) = (formal_torus_parameter E : E⟦X⟧)
    rw [formal_torus_parameter_value,formal_torus_parameter_value,map_add,map_one,PowerSeries.map_X]
  have hD : (diagonal (fun i => (↑((formal_torus_parameter ℂ)^v i) : ℂ⟦X⟧))).map f =
      diagonal (fun i => (↑((formal_torus_parameter E)^v i) : E⟦X⟧)) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.map_apply,Matrix.diagonal_apply_eq]
      have hh := congrArg (fun u : (E⟦X⟧)ˣ => ((u^v i : (E⟦X⟧)ˣ) : E⟦X⟧)) hU
      rw [← map_zpow] at hh
      exact hh
    · simp [Matrix.map_apply,Matrix.diagonal_apply,hij]
  rw [formalTorusMatrixOrbit]
  change formalMatrixRational ((P.map PowerSeries.C * _ * Q.map PowerSeries.C).map f)
  rw [Matrix.map_mul,Matrix.map_mul,hPQ,hD,hPQ]
  exact formalMatrixRational_mul
    (formalMatrixRational_mul (formalMatrixRational_C _) (formalMatrixRational_torusDiagonal v))
    (formalMatrixRational_C _)

theorem formal_complexNilpotent_scalarExtension_rational (P Q N : Matrix I I ℂ) (m : ℕ) :
    formalMatrixRational ((formalNilpotentMatrixOrbit P Q N m).map (PowerSeries.map (algebraMap ℂ E))) := by
  let f := PowerSeries.map (algebraMap ℂ E)
  have hPQ (M : Matrix I I ℂ) : (M.map PowerSeries.C).map f =
      (M.map (algebraMap ℂ E)).map PowerSeries.C :=
    Matrix.ext (fun i j => PowerSeries.map_C _ _)
  have hN : ((nilpotentExpPolynomial N m).map Polynomial.coeToPowerSeries.ringHom).map f =
      ((nilpotentExpPolynomial N m).map (Polynomial.map (algebraMap ℂ E))).map
        Polynomial.coeToPowerSeries.ringHom := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (f ((nilpotentExpPolynomial N m i j : ℂ[X]) : ℂ⟦X⟧)) =
      PowerSeries.coeff n (((nilpotentExpPolynomial N m i j).map (algebraMap ℂ E) : E[X]) : E⟦X⟧)
    rw [PowerSeries.coeff_map,Polynomial.coeff_coe,Polynomial.coeff_coe,Polynomial.coeff_map]
  rw [formalNilpotentMatrixOrbit]
  change formalMatrixRational ((P.map PowerSeries.C * _ * Q.map PowerSeries.C).map f)
  rw [Matrix.map_mul,Matrix.map_mul,hPQ,hN,hPQ]
  exact formalMatrixRational_mul
    (formalMatrixRational_mul (formalMatrixRational_C _) (formalMatrixRational_polynomial _))
    (formalMatrixRational_C _)

#print axioms formal_complexTorus_scalarExtension_rational
#print axioms formal_complexNilpotent_scalarExtension_rational
end Vienna08
