module
public import Vienna08.LowRankBellSchurEnergy
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
open Matrix
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

noncomputable section
local instance lowRankBellSchurBilinearScopedInstance1 : NormedAddCommGroup (lowRankBellTransverse →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTransverse) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
local instance lowRankBellSchurBilinearScopedInstance2 : NormedSpace ℝ (lowRankBellTransverse →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := lowRankBellTransverse) (F := ℝ) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

noncomputable def lowRankBellDirectionLinear :
    lowRankBellTransverse →ₗ[ℝ] Matrix LowRankBellIndex LowRankBellIndex ℂ where
  toFun := lowRankBellPTDirectionBlock
  map_add' v w := by
    have hPt (A B : Operator) : partialTranspose (A+B)=partialTranspose A+partialTranspose B := rfl
    change lowRankBellBlock (partialTranspose (chartDirection pauliBasis
      (((v+w).1 : lowRankBellRadial.ker) : Coord))) = _
    rw [show (((v+w).1 : lowRankBellRadial.ker) : Coord) =
        ((v.1 : lowRankBellRadial.ker) : Coord)+((w.1 : lowRankBellRadial.ker) : Coord) from rfl,
      chartDirection_add_real,hPt,lowRankBell_block_add]
  map_smul' s v := by
    have hPt (A : Operator) : partialTranspose (s • A)=s • partialTranspose A := rfl
    change lowRankBellBlock (partialTranspose (chartDirection pauliBasis
      (((s • v).1 : lowRankBellRadial.ker) : Coord))) = _
    rw [show (((s • v).1 : lowRankBellRadial.ker) : Coord) =
        s • ((v.1 : lowRankBellRadial.ker) : Coord) from rfl,
      chartDirection_smul_real,hPt,lowRankBell_block_smul]
    rfl

noncomputable def lowRankBellSchurCross (q : Coord) (v w : lowRankBellTransverse) : ℝ :=
  ((lowRankBellDirectionLinear v).toBlocks₁₂ * (lowRankBellPTCompression q)⁻¹ *
    (lowRankBellDirectionLinear w).toBlocks₂₁) () () |>.re

private theorem lowRankBell_schurCross_add_left (q : Coord) (v w k : lowRankBellTransverse) :
    lowRankBellSchurCross q (v+w) k = lowRankBellSchurCross q v k + lowRankBellSchurCross q w k := by
  unfold lowRankBellSchurCross
  rw [map_add]
  change ((((lowRankBellDirectionLinear v).toBlocks₁₂ + (lowRankBellDirectionLinear w).toBlocks₁₂) *
    (lowRankBellPTCompression q)⁻¹ * (lowRankBellDirectionLinear k).toBlocks₂₁) () ()).re = _
  let B₁ := (lowRankBellDirectionLinear v).toBlocks₁₂
  let B₂ := (lowRankBellDirectionLinear w).toBlocks₁₂
  let D := (lowRankBellPTCompression q)⁻¹
  let C := (lowRankBellDirectionLinear k).toBlocks₂₁
  have he : (B₁+B₂)*D*C = B₁*D*C + B₂*D*C := by rw [Matrix.add_mul,Matrix.add_mul]
  have he' := congrArg (fun M : Matrix Unit Unit ℂ => (M () ()).re) he
  change (((B₁+B₂)*D*C) () ()).re = ((B₁*D*C) () ()).re + ((B₂*D*C) () ()).re
  exact he'.trans (Complex.add_re _ _)

private theorem lowRankBell_schurCross_add_right (q : Coord) (v w k : lowRankBellTransverse) :
    lowRankBellSchurCross q v (w+k) = lowRankBellSchurCross q v w + lowRankBellSchurCross q v k := by
  unfold lowRankBellSchurCross
  rw [map_add]
  change (((lowRankBellDirectionLinear v).toBlocks₁₂ * (lowRankBellPTCompression q)⁻¹ * ((lowRankBellDirectionLinear w).toBlocks₂₁ +
    (lowRankBellDirectionLinear k).toBlocks₂₁)) () ()).re = _
  let B := (lowRankBellDirectionLinear v).toBlocks₁₂
  let D := (lowRankBellPTCompression q)⁻¹
  let C₁ := (lowRankBellDirectionLinear w).toBlocks₂₁
  let C₂ := (lowRankBellDirectionLinear k).toBlocks₂₁
  have he : B*D*(C₁+C₂) = B*D*C₁ + B*D*C₂ := Matrix.mul_add _ _ _
  have he' := congrArg (fun M : Matrix Unit Unit ℂ => (M () ()).re) he
  change ((B*D*(C₁+C₂)) () ()).re = ((B*D*C₁) () ()).re + ((B*D*C₂) () ()).re
  exact he'.trans (Complex.add_re _ _)

private theorem lowRankBell_schurCross_smul_left (q : Coord) (s : ℝ) (v w : lowRankBellTransverse) :
    lowRankBellSchurCross q (s • v) w = s * lowRankBellSchurCross q v w := by
  unfold lowRankBellSchurCross
  rw [map_smul]
  change (((s • (lowRankBellDirectionLinear v).toBlocks₁₂) * (lowRankBellPTCompression q)⁻¹ * (lowRankBellDirectionLinear w).toBlocks₂₁) () ()).re = _
  simp only [Matrix.smul_mul,Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

private theorem lowRankBell_schurCross_smul_right (q : Coord) (s : ℝ) (v w : lowRankBellTransverse) :
    lowRankBellSchurCross q v (s • w) = s * lowRankBellSchurCross q v w := by
  unfold lowRankBellSchurCross
  rw [map_smul]
  change (((lowRankBellDirectionLinear v).toBlocks₁₂ * (lowRankBellPTCompression q)⁻¹ * (s • (lowRankBellDirectionLinear w).toBlocks₂₁)) () ()).re = _
  simp only [Matrix.mul_smul,Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

noncomputable def lowRankBellSchurPolarLM (q : Coord) :
    lowRankBellTransverse →ₗ[ℝ] lowRankBellTransverse →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w => lowRankBellSchurCross q v w + lowRankBellSchurCross q w v
      map_add' w k := by
        rw [lowRankBell_schurCross_add_left,lowRankBell_schurCross_add_right]
        abel
      map_smul' s w := by
        simp only [lowRankBell_schurCross_smul_left,lowRankBell_schurCross_smul_right,
          RingHom.id_apply,smul_eq_mul,mul_add] }
  map_add' v w := by
    apply LinearMap.ext
    intro k
    change lowRankBellSchurCross q (v+w) k + lowRankBellSchurCross q k (v+w) = _
    simp only [lowRankBell_schurCross_add_left,lowRankBell_schurCross_add_right]
    change _ = (lowRankBellSchurCross q v k+lowRankBellSchurCross q k v) +
      (lowRankBellSchurCross q w k+lowRankBellSchurCross q k w)
    abel
  map_smul' s v := by
    apply LinearMap.ext
    intro k
    change lowRankBellSchurCross q (s • v) k + lowRankBellSchurCross q k (s • v) =
      s * (lowRankBellSchurCross q v k+lowRankBellSchurCross q k v)
    rw [lowRankBell_schurCross_smul_left,lowRankBell_schurCross_smul_right,mul_add]

noncomputable def lowRankBellSchurPolar (q : Coord) :
    lowRankBellTransverse →L[ℝ] lowRankBellTransverse →L[ℝ] ℝ :=
  let C : (lowRankBellTransverse →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (lowRankBellTransverse →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := lowRankBellTransverse) (F' := ℝ)
  let L : lowRankBellTransverse →ₗ[ℝ] (lowRankBellTransverse →L[ℝ] ℝ) :=
    C.toLinearMap.comp (lowRankBellSchurPolarLM q)
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := lowRankBellTransverse)
    (F' := lowRankBellTransverse →L[ℝ] ℝ) L

theorem lowRankBell_schurPolar_diag (q : Coord) (v : lowRankBellTransverse) :
    lowRankBellSchurPolar q v v = 2 * lowRankBellSchurEnergy q v := by
  change lowRankBellSchurEnergy q v + lowRankBellSchurEnergy q v = _
  ring

theorem lowRankBell_schurEnergy_grad (q : Coord) (v : lowRankBellTransverse) :
    HasFDerivAt (lowRankBellSchurEnergy q) (lowRankBellSchurPolar q v) v := by
  have hE : lowRankBellSchurEnergy q = fun x => (1/2 : ℝ) * lowRankBellSchurPolar q x x := by
    funext x
    rw [lowRankBell_schurPolar_diag]
    ring
  rw [hE]
  have hD : HasFDerivAt (lowRankBellSchurPolar q) (lowRankBellSchurPolar q) v :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := lowRankBellTransverse)
      (F := lowRankBellTransverse →L[ℝ] ℝ) (lowRankBellSchurPolar q)
  have hd := HasFDerivAt.clm_apply (𝕜 := ℝ) (E := lowRankBellTransverse)
    (G := lowRankBellTransverse) (H := ℝ) hD (hasFDerivAt_id (𝕜 := ℝ) v)
  have hd' := hd.const_mul (1/2 : ℝ)
  convert hd' using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    change lowRankBellSchurPolar q v w =
    (1/2 : ℝ) * (lowRankBellSchurPolar q v w + lowRankBellSchurPolar q w v)
    change lowRankBellSchurCross q v w + lowRankBellSchurCross q w v =
      (1/2 : ℝ) * ((lowRankBellSchurCross q v w + lowRankBellSchurCross q w v) +
        (lowRankBellSchurCross q w v + lowRankBellSchurCross q v w))
    ring

#print axioms lowRankBell_schurEnergy_grad
end
end Vienna08
