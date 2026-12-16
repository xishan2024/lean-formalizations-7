module
public import Vienna08.LowRankBellSmoothMatrix
public import Vienna08.LowRankBellSchurPosDef

@[expose] public section
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 2800000

abbrev LowRankBellBarrierParameter := ℝ × (Coord × (Coord × (ℝ × lowRankBellTransverse)))

noncomputable abbrev lowRankBellRegularQ (p : LowRankBellBarrierParameter) : Coord :=
  lowRankBellScaledCoordinates p.2.2.1 p.1 p.2.2.2.1 p.2.2.2.2

noncomputable def lowRankBellRegularFactor (p : LowRankBellBarrierParameter) : ℝ :=
  p.2.2.2.1 - p.1 * lowRankBellSchurEnergy (lowRankBellRegularQ p) p.2.2.2.2

noncomputable def lowRankBellRegularBarrier (p : LowRankBellBarrierParameter) : ℝ :=
  -logDet (affineState pauliBasis (lowRankBellRegularQ p)) -
    Real.log (lowRankBellPTCompression (lowRankBellRegularQ p)).det.re -
    Real.log (lowRankBellRegularFactor p) - dot p.2.1 (lowRankBellRegularQ p)

private noncomputable def lowRankBellRegularInclusion : lowRankBellTransverse →L[ℝ] Coord :=
  lowRankBellRadial.ker.subtypeL.comp
    (lowRankBellTransverse.subtypeL : lowRankBellTransverse →L[ℝ] lowRankBellRadial.ker)

theorem lowRankBell_regularQ_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n lowRankBellRegularQ := by
  have hT : ContDiff ℝ n (fun p : LowRankBellBarrierParameter =>
      (((p.2.2.2.2).1 : lowRankBellRadial.ker) : Coord)) := by
    have hI : ContDiff ℝ n (lowRankBellRegularInclusion : lowRankBellTransverse → Coord) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := lowRankBellTransverse)
        (F := Coord) (n := n) lowRankBellRegularInclusion
    change ContDiff ℝ n ((lowRankBellRegularInclusion : lowRankBellTransverse → Coord) ∘
      (fun r : LowRankBellBarrierParameter => r.2.2.2.2))
    exact hI.comp (by fun_prop)
  change ContDiff ℝ n (fun p : LowRankBellBarrierParameter =>
    p.2.2.1 + p.1 • (p.2.2.2.1 • lowRankBellRadialVector + ↑↑p.2.2.2.2))
  exact (by fun_prop : ContDiff ℝ n (fun p : LowRankBellBarrierParameter => p.2.2.1)).add
    (contDiff_fst.smul (((by fun_prop : ContDiff ℝ n
      (fun p : LowRankBellBarrierParameter => p.2.2.2.1)).smul contDiff_const).add hT))

private theorem lowRankBell_regularCompression_contDiffAt {n : WithTop ℕ∞}
    (p : LowRankBellBarrierParameter) (i j : Fin 3) :
    ContDiffAt ℝ n (fun r => lowRankBellPTCompression (lowRankBellRegularQ r) i j) p := by
  let M := fun r : LowRankBellBarrierParameter => partialTranspose
    (affineState pauliBasis (lowRankBellRegularQ r))
  have hQ : ContDiffAt ℝ n lowRankBellRegularQ p := lowRankBell_regularQ_contDiff.contDiffAt
  have hE (k : Fin 15) : ContDiffAt ℝ n (fun r => lowRankBellRegularQ r k) p :=
    (ContinuousLinearMap.proj k : Coord →L[ℝ] ℝ).contDiff.contDiffAt.comp p hQ
  change ContDiffAt ℝ n (fun r => lowRankBellBlock (M r) (Sum.inr i) (Sum.inr j)) p
  apply lowRank_contDiffAt_bellBlock_entry
  intro k l
  exact lowRank_contDiffAt_affineState_entry hE (k.1,l.2) (l.1,k.2)

theorem lowRankBell_regularEnergy_contDiffAt {n : WithTop ℕ∞} (p : LowRankBellBarrierParameter)
    (hD : (lowRankBellPTCompression (lowRankBellRegularQ p)).det ≠ 0) :
    ContDiffAt ℝ n (fun r => lowRankBellSchurEnergy (lowRankBellRegularQ r) r.2.2.2.2) p := by
  let M := fun r : LowRankBellBarrierParameter => partialTranspose
    (chartDirection pauliBasis (((r.2.2.2.2).1 : lowRankBellRadial.ker) : Coord))
  have hT : ContDiffAt ℝ n (fun r : LowRankBellBarrierParameter =>
      (((r.2.2.2.2).1 : lowRankBellRadial.ker) : Coord)) p := by
    have hI : ContDiff ℝ n (lowRankBellRegularInclusion : lowRankBellTransverse → Coord) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := lowRankBellTransverse)
        (F := Coord) (n := n) lowRankBellRegularInclusion
    change ContDiffAt ℝ n ((lowRankBellRegularInclusion : lowRankBellTransverse → Coord) ∘
      (fun r : LowRankBellBarrierParameter => r.2.2.2.2)) p
    exact (hI.comp (by fun_prop)).contDiffAt
  have hE (k : Fin 15) : ContDiffAt ℝ n (fun r : LowRankBellBarrierParameter =>
      (((r.2.2.2.2).1 : lowRankBellRadial.ker) : Coord) k) p :=
    (ContinuousLinearMap.proj k : Coord →L[ℝ] ℝ).contDiff.contDiffAt.comp p hT
  have hV (i j : LowRankBellIndex) : ContDiffAt ℝ n
      (fun r : LowRankBellBarrierParameter => lowRankBellPTDirectionBlock r.2.2.2.2 i j) p := by
    change ContDiffAt ℝ n (fun r => lowRankBellBlock (M r) i j) p
    apply lowRank_contDiffAt_bellBlock_entry
    intro i j
    exact lowRank_contDiffAt_chartDirection_entry hE (i.1,j.2) (j.1,i.2)
  let D := fun r : LowRankBellBarrierParameter => lowRankBellPTCompression (lowRankBellRegularQ r)
  let B := fun r : LowRankBellBarrierParameter => (lowRankBellPTDirectionBlock r.2.2.2.2).toBlocks₁₂
  let C := fun r : LowRankBellBarrierParameter => (lowRankBellPTDirectionBlock r.2.2.2.2).toBlocks₂₁
  have hI (i j : Fin 3) : ContDiffAt ℝ n (fun r => (D r)⁻¹ i j) p :=
    lowRank_contDiffAt_matrixInv_entry (lowRankBell_regularCompression_contDiffAt p) hD i j
  have hB (i : Unit) (j : Fin 3) : ContDiffAt ℝ n (fun r => B r i j) p := hV (Sum.inl i) (Sum.inr j)
  have hC (i : Fin 3) (j : Unit) : ContDiffAt ℝ n (fun r => C r i j) p := hV (Sum.inr i) (Sum.inl j)
  have hBI (i : Unit) (j : Fin 3) : ContDiffAt ℝ n (fun r => (B r * (D r)⁻¹) i j) p :=
    lowRank_contDiffAt_matrixMul_entry hB hI i j
  have hBIC : ContDiffAt ℝ n (fun r => (B r * (D r)⁻¹ * C r) () ()) p :=
    lowRank_contDiffAt_matrixMul_entry hBI hC () ()
  exact Complex.reCLM.contDiff.contDiffAt.comp p hBIC

theorem lowRankBell_regularFactor_contDiffAt {n : WithTop ℕ∞} (p : LowRankBellBarrierParameter)
    (hD : (lowRankBellPTCompression (lowRankBellRegularQ p)).det ≠ 0) :
    ContDiffAt ℝ n lowRankBellRegularFactor p := by
  have hR := lowRankBell_regularEnergy_contDiffAt (n := n) p hD
  unfold lowRankBellRegularFactor
  exact (by fun_prop : ContDiffAt ℝ n (fun r : LowRankBellBarrierParameter => r.2.2.2.1) p).sub
    (contDiffAt_fst.mul hR)

theorem lowRankBell_regularBarrier_contDiffAt {n : WithTop ℕ∞}
    (p : LowRankBellBarrierParameter)
    (hA : (affineState pauliBasis (lowRankBellRegularQ p)).PosDef)
    (hD : (lowRankBellPTCompression (lowRankBellRegularQ p)).PosDef)
    (hS : 0 < lowRankBellRegularFactor p) :
    ContDiffAt ℝ n lowRankBellRegularBarrier p := by
  have hQ : ContDiffAt ℝ n lowRankBellRegularQ p := lowRankBell_regularQ_contDiff.contDiffAt
  have hE := fun k => (ContinuousLinearMap.proj k : Coord →L[ℝ] ℝ).contDiff.contDiffAt.comp p hQ
  have hM : ContDiffAt ℝ n (fun p' : LowRankBellBarrierParameter =>
      logDet (affineState pauliBasis (lowRankBellRegularQ p'))) p := by
    unfold logDet
    exact (Complex.reCLM.contDiff.contDiffAt.comp p
      (lowRank_contDiffAt_matrixDet (lowRank_contDiffAt_affineState_entry hE))).log
        (Complex.pos_iff.mp hA.det_pos).1.ne'
  have hCompressed : ContDiffAt ℝ n (fun p' : LowRankBellBarrierParameter =>
      Real.log (lowRankBellPTCompression (lowRankBellRegularQ p')).det.re) p := by
    exact (Complex.reCLM.contDiff.contDiffAt.comp p
      (lowRank_contDiffAt_matrixDet (lowRankBell_regularCompression_contDiffAt p))).log
        (Complex.pos_iff.mp hD.det_pos).1.ne'
  have hF := (lowRankBell_regularFactor_contDiffAt (n := n) p hD.det_pos.ne').log hS.ne'
  have hY : ContDiffAt ℝ n (fun p' : LowRankBellBarrierParameter =>
      dot p'.2.1 (lowRankBellRegularQ p')) p := by
    unfold dot
    apply ContDiffAt.sum
    intro i _
    exact (by fun_prop : ContDiffAt ℝ n (fun p' : LowRankBellBarrierParameter => p'.2.1 i) p).mul (hE i)
  exact ((hM.neg.sub hCompressed).sub hF).sub hY

theorem lowRankBell_regularBarrier_eq_actual {z : Coord} (hz : z ∈ lowRankBellLimitFace)
    {σ : ℝ} (hσ : 0 < σ) (y : Coord) (u : ℝ) (v : lowRankBellTransverse)
    (hD : (lowRankBellPTCompression (lowRankBellScaledCoordinates z σ u v)).PosDef)
    (hS : 0 < lowRankBellRegularFactor (σ,y,z,u,v)) :
    let q := lowRankBellScaledCoordinates z σ u v
    tiltedObjective lowRankBellInput σ⁻¹ y q =
      σ⁻¹ * entropyObjective lowRankBellInput q + lowRankBellRegularBarrier (σ,y,z,u,v)
        - Real.log σ := by
  dsimp only
  unfold tiltedObjective lowRankBellRegularBarrier lowRankBellRegularFactor
  rw [lowRankBell_scaled_logDet hz hσ u v hD hS]
  ring

theorem lowRankBell_compression_det_eq_completed {z : Coord} (hz : z ∈ lowRankBellLimitFace) :
    (lowRankBellPTCompression z).det =
      (partialTranspose (affineState pauliBasis z)+lowRankBellAntisymmetricProj).det := by
  have hh := lowRankBell_scaled_pt_fromBlocks hz 0 0 (0 : lowRankBellTransverse)
  have hq : lowRankBellScaledCoordinates z 0 0 0 = z := by simp [lowRankBellScaledCoordinates]
  rw [hq] at hh
  have hh' : lowRankBellPTBlock z =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (lowRankBellPTCompression z) := by
    convert hh using 1 <;> simp
    rfl
  rw [← lowRankBell_block_det,lowRankBell_block_add,lowRankBell_block_projection]
  change _ = (lowRankBellPTBlock z + Matrix.single (Sum.inl ()) (Sum.inl ()) 1).det
  rw [hh']
  have he : Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (lowRankBellPTCompression z) +
      Matrix.single (Sum.inl ()) (Sum.inl ()) (1:ℂ) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (lowRankBellPTCompression z) := by
    ext (i|i) (j|j) <;> simp [Matrix.single_apply]
  rw [he,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]

theorem lowRankBell_regularBarrier_zero {z : Coord} (hz : z ∈ lowRankBellLimitFace)
    (y : Coord) (u : ℝ) (v : lowRankBellTransverse) :
    lowRankBellRegularBarrier (0,y,z,u,v) = lowRankBellFaceBarrier y z - Real.log u := by
  have he : lowRankBellRegularQ (0,y,z,u,v) = z := by simp [lowRankBellScaledCoordinates]
  have hF : lowRankBellRegularFactor (0,y,z,u,v) = u := by simp [lowRankBellRegularFactor]
  unfold lowRankBellRegularBarrier lowRankBellFaceBarrier
  rw [he,hF,lowRankBell_compression_det_eq_completed hz]
  unfold logDet
  ring

#print axioms lowRankBell_regularBarrier_contDiffAt
#print axioms lowRankBell_regularBarrier_zero
#print axioms lowRankBell_regularBarrier_eq_actual
end Vienna08
