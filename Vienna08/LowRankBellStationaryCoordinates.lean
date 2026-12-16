module
public import Vienna08.LowRankBellTangentFace

@[expose] public section
open Matrix Set Filter
open scoped Topology
namespace Vienna08
set_option maxHeartbeats 1100000

abbrev LowRankBellUnknown := ℝ × (lowRankBellTangential × lowRankBellTransverse)

noncomputable abbrev lowRankBellTanDir (k : lowRankBellTangential) : Coord :=
  ((k.1 : lowRankBellRadial.ker) : Coord)

noncomputable abbrev lowRankBellTransDir (v : lowRankBellTransverse) : Coord :=
  ((v.1 : lowRankBellRadial.ker) : Coord)

noncomputable def lowRankBellChart (q0 : Coord) (σ : ℝ) (p : LowRankBellUnknown) : Coord :=
  lowRankBellScaledCoordinates (q0+lowRankBellTanDir p.2.1) σ p.1 p.2.2

noncomputable def lowRankBellScaleLinear (σ : ℝ) : LowRankBellUnknown →ₗ[ℝ] Coord :=
  let X := lowRankBellTangential × lowRankBellTransverse
  let ab := LinearMap.snd ℝ ℝ X
  let k := lowRankBellTangential.subtype.comp
    ((LinearMap.fst ℝ lowRankBellTangential lowRankBellTransverse).comp ab)
  let v := lowRankBellTransverse.subtype.comp
    ((LinearMap.snd ℝ lowRankBellTangential lowRankBellTransverse).comp ab)
  lowRankBellRadialSplit.symm.toLinearMap.comp
    ((σ • LinearMap.fst ℝ ℝ X).prod (k+σ • v))

theorem lowRankBell_scaleLinear_formula (σ : ℝ) (p : LowRankBellUnknown) :
    lowRankBellScaleLinear σ p = lowRankBellTanDir p.2.1 +
      σ • (p.1 • lowRankBellRadialVector + lowRankBellTransDir p.2.2) := by
  change (σ*p.1) • lowRankBellRadialVector + (lowRankBellTanDir p.2.1 +
    σ • lowRankBellTransDir p.2.2) = _
  rw [smul_add,smul_smul]
  abel

theorem lowRankBell_scaleLinear_surjective {σ : ℝ} (hσ : σ ≠ 0) :
    Function.Surjective (lowRankBellScaleLinear σ) := by
  intro q
  let r := (lowRankBellRadialSplit q).1
  let k := (lowRankBellRadialSplit q).2
  let b := (Submodule.prodEquivOfIsCompl _ _ lowRankBellTangential_compl).symm k
  have hkb : ((b.1 : lowRankBellTangential) : lowRankBellRadial.ker) +
      ((b.2 : lowRankBellTransverse) : lowRankBellRadial.ker) = k :=
    (Submodule.prodEquivOfIsCompl _ _ lowRankBellTangential_compl).apply_symm_apply k
  refine ⟨(σ⁻¹*r,b.1,σ⁻¹ • b.2), ?_⟩
  apply lowRankBellRadialSplit.injective
  change lowRankBellRadialSplit (lowRankBellRadialSplit.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change σ * (σ⁻¹*r) = r
    rw [← mul_assoc,mul_inv_cancel₀ hσ,one_mul]
  · change ((b.1 : lowRankBellTangential) : lowRankBellRadial.ker) +
      σ • (σ⁻¹ • ((b.2 : lowRankBellTransverse) : lowRankBellRadial.ker)) = k
    rw [smul_smul,mul_inv_cancel₀ hσ,one_smul,hkb]

theorem lowRankBell_chart_eq_affine (q0 : Coord) (σ : ℝ) (p : LowRankBellUnknown) :
    lowRankBellChart q0 σ p = q0 + lowRankBellScaleLinear σ p := by
  rw [lowRankBell_scaleLinear_formula]
  unfold lowRankBellChart lowRankBellScaledCoordinates
  abel

#print axioms lowRankBell_scaleLinear_surjective
end Vienna08
