module
public import Vienna08.PolynomialMatrixArcFormalization
public import Vienna08.FormalMatrixFirstOrder

@[expose] public section
open Matrix Polynomial NormedSpace
open scoped PowerSeries
namespace Vienna08

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def formalNilpotentMatrixOrbit (P Q N : Matrix I I ℂ) (m : ℕ) :
    Matrix I I ℂ⟦X⟧ :=
  P.map PowerSeries.C * (nilpotentExpPolynomial N m).map Polynomial.coeToPowerSeries.ringHom *
    Q.map PowerSeries.C

theorem formalNilpotentPolynomial_first (N : Matrix I I ℂ) {m : ℕ} (hm : 1<m) :
    formalMatrixFirst ((nilpotentExpPolynomial N m).map Polynomial.coeToPowerSeries.ringHom) = N := by
  apply Matrix.ext
  intro i j
  change PowerSeries.coeff 1 ((nilpotentExpPolynomial N m i j : ℂ[X]) : ℂ⟦X⟧) = N i j
  rw [Polynomial.coeff_coe]
  simp only [nilpotentExpPolynomial,finset_sum_coeff,coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro k hk hne
    simp [hne,Ne.symm hne]
  · intro h
    exact (h (Finset.mem_range.mpr hm)).elim

theorem formalNilpotentPolynomial_const (N : Matrix I I ℂ) {m : ℕ} (hm : 0<m) :
    formalMatrixConst ((nilpotentExpPolynomial N m).map Polynomial.coeToPowerSeries.ringHom) = 1 := by
  apply Matrix.ext
  intro i j
  change PowerSeries.constantCoeff ((nilpotentExpPolynomial N m i j : ℂ[X]) : ℂ⟦X⟧) =
    (1 : Matrix I I ℂ) i j
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe]
  simp only [nilpotentExpPolynomial,finset_sum_coeff,coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k hk hne
    simp [hne,Ne.symm hne]
  · intro h
    exact (h (Finset.mem_range.mpr hm)).elim

theorem formalNilpotentMatrixOrbit_const (P Q N : Matrix I I ℂ) {m : ℕ} (hm : 1<m) (h : P*Q=1) :
    formalMatrixConst (formalNilpotentMatrixOrbit P Q N m) = 1 := by
  rw [formalNilpotentMatrixOrbit,formalMatrix_const_conjugate,
    formalNilpotentPolynomial_const N (by omega),Matrix.mul_one,h]

theorem formalNilpotentMatrixOrbit_first (P Q N : Matrix I I ℂ) {m : ℕ} (hm : 1<m) :
    formalMatrixFirst (formalNilpotentMatrixOrbit P Q N m) = P*N*Q := by
  rw [formalNilpotentMatrixOrbit,formalMatrix_first_conjugate,formalNilpotentPolynomial_first N hm]

theorem formalNilpotentMatrixOrbit_equations (P Q N : Matrix I I ℂ) {m : ℕ}
    (hm : N^m=0) (hPQ : P*Q=1) (hQP : Q*P=1)
    (p : MvPolynomial (I×I) ℂ)
    (h : ∀ t : ℂ, MvPolynomial.eval (fun k : I×I => exp (t • (P*N*Q)) k.1 k.2) p=0) :
    p.eval₂ PowerSeries.C (fun k : I×I => formalNilpotentMatrixOrbit P Q N m k.1 k.2)=0 := by
  let f := (Polynomial.coeToPowerSeries.ringHom : ℂ[X] →+* ℂ⟦X⟧)
  have hc (A : Matrix I I ℂ) : (A.map (Polynomial.C : ℂ →+* ℂ[X])).map f = A.map PowerSeries.C := by
    apply Matrix.ext
    intro i j
    change (((Polynomial.C (A i j)) : ℂ[X]) : ℂ⟦X⟧) = PowerSeries.C (A i j)
    exact Polynomial.coe_C _
  have he : (P.map (Polynomial.C : ℂ →+* ℂ[X]) * nilpotentExpPolynomial N m *
      Q.map (Polynomial.C : ℂ →+* ℂ[X])).map f = formalNilpotentMatrixOrbit P Q N m := by
    rw [Matrix.map_mul,Matrix.map_mul,hc,hc]
    rfl
  rw [← he]
  exact nilpotent_conjugateMatrixArc_formal_equations P Q N hm hPQ hQP p h

#print axioms formalNilpotentMatrixOrbit_const
#print axioms formalNilpotentMatrixOrbit_first
#print axioms formalNilpotentMatrixOrbit_equations
end Vienna08
