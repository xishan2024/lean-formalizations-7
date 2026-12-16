module

public import Vienna08.PPTProductAdapter
public import ThreeCopyQutritWerner.TwoQubitPPTSufficiency

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder BigOperators
namespace Vienna08

theorem isPPT_isSeparable {A : Operator} (hp : isPPT A) : isSeparable A := by
  have hpsd : A.PosSemidef := positiveSemidefinite_iff_matrix.mp hp.1.1
  have hpt : (ThreeCopyQutritWerner.partialTranspose A).PosSemidef :=
    positiveSemidefinite_iff_matrix.mp hp.2
  obtain ⟨n,w,P,Q,hw,hP,hQ,he⟩ := ThreeCopyQutritWerner.twoQubit_ppt_separable A hpsd hpt
  apply positiveProductExpansion_isSeparable hp.1.2 n w P Q hw hP hQ
  intro i j
  have he' := congrFun (congrFun he i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply] at he'
  exact he'

end Vienna08
