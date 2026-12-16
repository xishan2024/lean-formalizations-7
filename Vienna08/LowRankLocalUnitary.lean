module
public import Vienna08.EntropyUnitarySymmetry
public import Vienna08.InitialAverage
public import Vienna08.SeparableMinimizer

@[expose] public section
open Matrix Set Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

abbrev LowRankQubitUnitary := Matrix.unitaryGroup Qubit ℂ

noncomputable def lowRankLocalTensorUnitary (U V : LowRankQubitUnitary) : unitary Operator :=
  ⟨(U : Matrix Qubit Qubit ℂ) ⊗ₖ (V : Matrix Qubit Qubit ℂ),
    Matrix.kronecker_mem_unitary U.property V.property⟩

noncomputable def lowRankUnitaryConj (U : unitary Operator) :=
  Unitary.conjStarAlgAut ℂ Operator U

theorem lowRank_local_conj_partialTranspose (U V : LowRankQubitUnitary) (A : Operator) :
    partialTranspose (lowRankUnitaryConj (lowRankLocalTensorUnitary U V) A) =
      lowRankUnitaryConj (lowRankLocalTensorUnitary U (Matrix.UnitaryGroup.map_star V)) (partialTranspose A) := by
  unfold lowRankUnitaryConj
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [partialTranspose, lowRankLocalTensorUnitary, Matrix.star_eq_conjTranspose,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Qubit,
    Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.map_apply,
    Matrix.UnitaryGroup.map_star,star_mul,star_star]
  ring

theorem lowRank_det_conj (U : unitary Operator) (A : Operator) :
    (lowRankUnitaryConj U A).det = A.det := by
  have hu : ((U : Operator).det) * (star (U : Operator)).det = 1 := by
    rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
  unfold lowRankUnitaryConj
  rw [Unitary.conjStarAlgAut_apply,Matrix.det_mul,Matrix.det_mul]
  calc
    _ = A.det * ((U : Operator).det * (star (U : Operator)).det) := by ring
    _ = _ := by rw [hu,mul_one]

noncomputable def lowRankUnitaryCoord (U : unitary Operator) (q : Coord) : Coord :=
  pauliCoordinates (lowRankUnitaryConj U (affineState pauliBasis q))

theorem lowRank_affine_unitaryCoord (U : unitary Operator) (q : Coord) :
    affineState pauliBasis (lowRankUnitaryCoord U q) =
      lowRankUnitaryConj U (affineState pauliBasis q) := by
  apply affinePauli_reconstruct
  · apply hermitian_iff_matrix.mpr
    change IsSelfAdjoint (lowRankUnitaryConj U (affineState pauliBasis q))
    exact (hermitian_iff_matrix.mp (affinePauli_hermitian q)).isSelfAdjoint.map (lowRankUnitaryConj U)
  · exact (trace_unitary_conj U _).trans (affinePauli_trace q)

theorem lowRank_coordinateReadout_trace (A : Operator) (k : Fin 15) :
    coordinateReadout A k = (A * pauliBasis k).trace := by
  rw [coordinateReadout_half]
  unfold fullPauliCoefficient Matrix.trace Matrix.diag
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, pauliBasis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem lowRank_pauliCoordinates_sub (A B : Operator) :
    pauliCoordinates (A-B) = pauliCoordinates A - pauliCoordinates B := by
  funext i
  simp only [pauliCoordinates,Pi.sub_apply,lowRank_coordinateReadout_trace,
    Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]

theorem lowRank_pauliCoordinates_chartDirection (v : Coord) :
    pauliCoordinates (chartDirection pauliBasis v) = v := by
  rw [chartDirection_eq_sub_affine,lowRank_pauliCoordinates_sub,
    pauliCoordinates_affinePauli,pauliCoordinates_affinePauli,sub_zero]

theorem lowRank_trace_chartDirection (q r : Coord) :
    ((chartDirection pauliBasis q) * (chartDirection pauliBasis r)).trace.re = dot q r := by
  let R := chartDirection pauliBasis r
  have hR (k : Fin 15) : (pauliBasis k * R).trace.re = r k := by
    have h := congrArg (fun v : Coord => v k) (lowRank_pauliCoordinates_chartDirection r)
    change (coordinateReadout R k).re = r k at h
    rw [lowRank_coordinateReadout_trace,Matrix.trace_mul_comm] at h
    exact h
  change ∀ k : Fin 15, (pauliBasis k * chartDirection pauliBasis r).trace.re = r k at hR
  have hQ : chartDirection pauliBasis q = ∑ k : Fin 15, (q k : ℂ) • pauliBasis k := by
    ext i j
    simp [chartDirection,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [hQ,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
  simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hR,dot]

theorem lowRank_chartDirection_unitaryCoord (U : unitary Operator) (q : Coord) :
    chartDirection pauliBasis (lowRankUnitaryCoord U q) =
      lowRankUnitaryConj U (chartDirection pauliBasis q) := by
  have h0 : lowRankUnitaryConj U (affineState pauliBasis 0) = affineState pauliBasis 0 := by
    rw [affineState_eq_mixed_add_sum]
    simp only [Pi.zero_apply,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,add_zero]
    rw [maximallyMixed_eq_smul_one,map_smul,map_one]
  rw [chartDirection_eq_sub_affine,lowRank_affine_unitaryCoord,chartDirection_eq_sub_affine,map_sub,h0]

theorem lowRank_dot_unitaryCoord (U : unitary Operator) (q r : Coord) :
    dot (lowRankUnitaryCoord U q) (lowRankUnitaryCoord U r) = dot q r := by
  rw [← lowRank_trace_chartDirection,lowRank_chartDirection_unitaryCoord,
    lowRank_chartDirection_unitaryCoord,← map_mul]
  change (Unitary.conjStarAlgAut ℂ Operator U _).trace.re = _
  rw [trace_unitary_conj,lowRank_trace_chartDirection]

theorem lowRank_unitaryCoord_inverse (U : unitary Operator) (q : Coord) :
    lowRankUnitaryCoord (star U) (lowRankUnitaryCoord U q) = q := by
  apply affinePauli_injective
  rw [lowRank_affine_unitaryCoord,lowRank_affine_unitaryCoord]
  unfold lowRankUnitaryConj
  rw [← Unitary.conjStarAlgAut_symm]
  exact StarAlgEquiv.symm_apply_apply _ _

#print axioms lowRank_local_conj_partialTranspose
#print axioms lowRank_dot_unitaryCoord
end Vienna08
