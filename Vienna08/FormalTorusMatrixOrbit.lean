module
public import Vienna08.FormalTorusRationalParameter
public import Vienna08.FormalMatrixFirstOrder
public import Vienna08.TorusMatrixArcFormalization

@[expose] public section
open Matrix
open scoped PowerSeries LaurentSeries RatFunc
namespace Vienna08
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def formalTorusMatrixOrbit (P Q : Matrix I I ℂ) (v : I → ℤ) :
    Matrix I I ℂ⟦X⟧ :=
  P.map PowerSeries.C * diagonal (fun i => (↑((formal_torus_parameter ℂ)^(v i)) : ℂ⟦X⟧)) *
    Q.map PowerSeries.C

theorem formalTorusMatrixOrbit_const (P Q : Matrix I I ℂ) (v : I → ℤ) (h : P*Q=1) :
    formalMatrixConst (formalTorusMatrixOrbit P Q v) = 1 := by
  rw [formalTorusMatrixOrbit,formalMatrix_const_conjugate]
  have hD : formalMatrixConst (diagonal (fun i =>
      (↑((formal_torus_parameter ℂ)^(v i)) : ℂ⟦X⟧))) = 1 := by
    have hU : Units.map (PowerSeries.constantCoeff (R:=ℂ)).toMonoidHom
      (formal_torus_parameter ℂ) = 1 := Units.ext (by simp)
    ext i j
    by_cases h : i=j
    · subst j
      simp only [formalMatrixConst,Matrix.map_apply,Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
      change ((Units.map (PowerSeries.constantCoeff (R:=ℂ)).toMonoidHom
        ((formal_torus_parameter ℂ)^v i) : ℂˣ) : ℂ) = 1
      rw [map_zpow,hU,_root_.one_zpow]
      rfl
    · simp [formalMatrixConst,Matrix.map_apply,Matrix.diagonal_apply,Matrix.one_apply,h]
  rw [hD,Matrix.mul_one,h]

theorem formalTorusMatrixOrbit_first (P Q : Matrix I I ℂ) (v : I → ℤ) :
    formalMatrixFirst (formalTorusMatrixOrbit P Q v) =
      P*diagonal (fun i => (v i:ℂ))*Q := by
  rw [formalTorusMatrixOrbit,formalMatrix_first_conjugate]
  have hD : formalMatrixFirst (diagonal (fun i =>
      (↑((formal_torus_parameter ℂ)^(v i)) : ℂ⟦X⟧))) = diagonal (fun i => (v i:ℂ)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [formalMatrixFirst,Matrix.map_apply,formal_torus_parameter_zpow_coeff]
    · simp [formalMatrixFirst,Matrix.map_apply,Matrix.diagonal_apply,h]
  rw [hD]

theorem formalTorusMatrixOrbit_equations (P Q : Matrix I I ℂ) (v : I → ℤ)
    (p : MvPolynomial (I×I) ℂ)
    (h : ∀ q : ℂˣ, MvPolynomial.eval (fun i : I×I =>
      (P*diagonal (fun j => (↑(q^(v j)) : ℂ))*Q) i.1 i.2) p = 0) :
    p.eval₂ PowerSeries.C (fun i : I×I => formalTorusMatrixOrbit P Q v i.1 i.2) = 0 :=
  torus_conjugateMatrixArc_formal_equations P Q v p h PowerSeries.C (formal_torus_parameter ℂ)

#print axioms formalTorusMatrixOrbit_const
#print axioms formalTorusMatrixOrbit_first
#print axioms formalTorusMatrixOrbit_equations
end Vienna08
