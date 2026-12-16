module
public import Vienna08.LowRankBellCoordinates

@[expose] public section
open Matrix Set
namespace Vienna08

noncomputable def lowRankBellScaledCoordinates (z : Coord) (σ u : ℝ)
    (v : lowRankBellTransverse) : Coord :=
  z + σ • (u • lowRankBellRadialVector + ((v.1 : lowRankBellRadial.ker) : Coord))

/-- Both Bell cross compressions, and the spin-flipped scalar compression,
have their exact linear scaling in the desingularized chart. -/
theorem lowRankBell_scaled_compressions {z : Coord} (hz : z ∈ lowRankBellLimitFace)
    (σ u : ℝ) (v : lowRankBellTransverse) :
    let a := affineState pauliBasis (lowRankBellScaledCoordinates z σ u v)
    let p := lowRankBellInput
    let q := lowRankBellAntisymmetricProj
    ((q * partialTranspose a).trace.re = σ*u) ∧
      ((1-p)*a*p,(1-q)*partialTranspose a*q) =
        σ • lowRankBellCross ((v.1 : lowRankBellRadial.ker) : Coord) := by
  let P := lowRankBellInput
  let Q := lowRankBellAntisymmetricProj
  let A := affineState pauliBasis z
  let T := u • lowRankBellRadialVector + ((v.1 : lowRankBellRadial.ker) : Coord)
  have hRad : lowRankBellRadial T = u := by
    change lowRankBellRadial (u • lowRankBellRadialVector + ((v.1 : lowRankBellRadial.ker) : Coord)) = u
    simp [LinearMap.mem_ker.mp v.1.property, lowRankBellRadialVector_action.1]
  have hCross : lowRankBellCross T = lowRankBellCross ((v.1 : lowRankBellRadial.ker) : Coord) := by
    change lowRankBellCross (u • lowRankBellRadialVector + ((v.1 : lowRankBellRadial.ker) : Coord)) = _
    simp [lowRankBellRadialVector_action.2]
  have hA : A*P=(1/2 : ℂ) • P := hz.2.1
  have hPT : partialTranspose A * Q=0 := hz.2.2
  have hTr : (Q * partialTranspose A).trace.re=0 := by
    rw [Matrix.trace_mul_comm,hPT,Matrix.trace_zero,Complex.zero_re]
  have hCrossA : (1-P)*A*P=0 := by
    rw [Matrix.mul_assoc,hA,Matrix.mul_smul,sub_mul,one_mul,lowRankBellInput_idem,sub_self,smul_zero]
  have hCrossPT : (1-Q)*partialTranspose A*Q=0 := by
    rw [Matrix.mul_assoc,hPT,mul_zero]
  have hEq : affineState pauliBasis (lowRankBellScaledCoordinates z σ u v) =
      A + σ • chartDirection pauliBasis T := affineState_add_direction _ _ _ _
  have hEqPT : partialTranspose (A + σ • chartDirection pauliBasis T) =
      partialTranspose A + σ • partialTranspose (chartDirection pauliBasis T) := rfl
  dsimp only
  rw [hEq,hEqPT]
  constructor
  · rw [mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,Complex.add_re,hTr,zero_add]
    change (σ • (Q * partialTranspose (chartDirection pauliBasis T)).trace).re = σ*u
    simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg (σ * ·) hRad
  · rw [← hCross]
    change ((1-P)*(A+σ • chartDirection pauliBasis T)*P,
      (1-Q)*(partialTranspose A+σ • partialTranspose (chartDirection pauliBasis T))*Q) =
      (σ • ((1-P)*chartDirection pauliBasis T*P),
        σ • ((1-Q)*partialTranspose (chartDirection pauliBasis T)*Q))
    simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,hCrossA,hCrossPT,zero_add]

#print axioms lowRankBell_scaled_compressions
end Vienna08
