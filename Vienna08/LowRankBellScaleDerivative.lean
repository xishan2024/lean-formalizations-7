module
public import Vienna08.LowRankBellRegularBarrier

@[expose] public section
open Matrix Set
open scoped Topology ComplexOrder MatrixOrder
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

noncomputable def lowRankBellReducedBase (y q : Coord) : ℝ :=
  -logDet (affineState pauliBasis q) - Real.log (lowRankBellPTCompression q).det.re - dot y q

theorem lowRankBell_reducedBase_contDiffAt {n : WithTop ℕ∞} (y q : Coord)
    (hA : (affineState pauliBasis q).PosDef)
    (hD : (lowRankBellPTCompression q).PosDef) :
    ContDiffAt ℝ n (lowRankBellReducedBase y) q := by
  let P := fun z : Coord => ((0,y,z,1,0) : LowRankBellBarrierParameter)
  have hP : ContDiffAt ℝ n P q := by unfold P; fun_prop
  have hq : lowRankBellRegularQ (P q) = q := by simp [P,lowRankBellScaledCoordinates]
  have hF : lowRankBellRegularFactor (P q) = 1 := by simp [P,lowRankBellRegularFactor]
  have hB := lowRankBell_regularBarrier_contDiffAt (n := n) (P q) (hq.symm ▸ hA)
    (show (lowRankBellPTCompression (lowRankBellRegularQ (P q))).PosDef by rw [hq]; exact hD)
    (by rw [hF]; norm_num)
  have he : lowRankBellRegularBarrier ∘ P = lowRankBellReducedBase y := by
    funext z
    simp [Function.comp_def,P,lowRankBellRegularBarrier,lowRankBellRegularFactor,
      lowRankBellReducedBase,lowRankBellScaledCoordinates]
  rw [← he]
  exact hB.comp q hP

/-- Exact scale derivative of the regularized Bell barrier at zero. Its
transverse derivative supplies the Schur part of the limiting residual. -/
theorem lowRankBell_hasDerivAt_regularBarrier_scale_zero {z y : Coord}
    (hA : (affineState pauliBasis z).PosDef)
    (hD : (lowRankBellPTCompression z).PosDef) {u : ℝ} (hu : u ≠ 0)
    (v : lowRankBellTransverse) :
    HasDerivAt (fun σ : ℝ => lowRankBellRegularBarrier (σ,y,z,u,v))
      (fderiv ℝ (lowRankBellReducedBase y) z
        (u • lowRankBellRadialVector + ((v.1 : lowRankBellRadial.ker) : Coord)) +
        (lowRankBellSchurEnergy z v)/u) 0 := by
  let w := u • lowRankBellRadialVector + ((v.1 : lowRankBellRadial.ker) : Coord)
  let P := fun σ : ℝ => ((σ,y,z,u,v) : LowRankBellBarrierParameter)
  let Q := fun σ : ℝ => z+σ • w
  let R := fun σ : ℝ => lowRankBellSchurEnergy (Q σ) v
  have hQ0 : Q 0 = z := by simp [Q]
  have hP : ContDiffAt ℝ 1 P 0 := by unfold P; fun_prop
  have hq : lowRankBellRegularQ (P 0) = z := by simp [P,lowRankBellScaledCoordinates]
  have hD' : (lowRankBellPTCompression (lowRankBellRegularQ (P 0))).det ≠ 0 := by
    rw [hq]
    exact hD.det_pos.ne'
  have hR : DifferentiableAt ℝ R 0 := by
    have hh := (lowRankBell_regularEnergy_contDiffAt (n := 1) (P 0) hD').comp 0 hP
    exact hh.differentiableAt (by norm_num)
  have dr : HasDerivAt (fun σ : ℝ => u-σ * R σ) (-R 0) 0 := by
    simpa only [id_eq,Pi.mul_apply,one_mul,zero_mul,add_zero,zero_sub] using
      (((hasDerivAt_id (0:ℝ)).mul hR.hasDerivAt).const_sub u)
  have hl : HasDerivAt (fun σ : ℝ => -Real.log (u-σ * R σ)) (R 0 / u) 0 := by
    have hh := (Real.hasDerivAt_log (show u-(0:ℝ)*R 0 ≠ 0 by simpa using hu)).comp (0:ℝ) dr
    convert hh.neg using 1
    · rfl
    · simp [div_eq_mul_inv,mul_comm]
  have dq : HasDerivAt Q w 0 := by
    simpa only [Q,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
  have hBase := ((lowRankBell_reducedBase_contDiffAt (n := 1) y z hA hD).differentiableAt
    (by norm_num)).hasFDerivAt
  have hBase' : HasFDerivAt (lowRankBellReducedBase y)
      (fderiv ℝ (lowRankBellReducedBase y) z) (Q 0) := hQ0.symm ▸ hBase
  have dB := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := Coord) (E := ℝ) (0:ℝ) hBase' dq
  have hR0 : R 0 = lowRankBellSchurEnergy z v := by dsimp [R]; rw [hQ0]
  rw [hR0] at hl
  have hd := dB.add hl
  convert hd using 1
  funext σ
  change lowRankBellRegularBarrier (P σ) = _
  unfold lowRankBellRegularBarrier lowRankBellRegularFactor lowRankBellReducedBase
  change _ = -logDet (affineState pauliBasis (Q σ)) -
    Real.log (lowRankBellPTCompression (Q σ)).det.re - dot y (Q σ) +
      (-Real.log (u-σ*R σ))
  have hh : lowRankBellRegularQ (P σ) = Q σ := rfl
  rw [hh]
  change _ - Real.log (u-σ*R σ) - _ = _
  ring

#print axioms lowRankBell_hasDerivAt_regularBarrier_scale_zero
end Vienna08
