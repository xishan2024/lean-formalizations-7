module

public import Vienna08.TiltedDirectionalHessian

@[expose] public section

open Filter Matrix Set
open scoped BigOperators ComplexOrder Topology

namespace Vienna08

theorem eventually_mem_strictPauliDomain_line {q : Coord}
    (hq : q ∈ strictDomain pauliBasis) (w : Coord) :
    ∀ᶠ s : ℝ in 𝓝 0, q + s • w ∈ strictDomain pauliBasis := by
  have hc : Continuous (fun s : ℝ => q + s • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hc.continuousAt
    (strictPauliDomain_open.mem_nhds (by simpa only [zero_smul, add_zero] using hq))

theorem tiltedSecondDirectional_add_first (ρ : Operator) (t : ℝ) {q : Coord}
    (hq : q ∈ strictDomain pauliBasis) (v z w : Coord) :
    tiltedSecondDirectional ρ t q (v + z) w =
      tiltedSecondDirectional ρ t q v w + tiltedSecondDirectional ρ t q z w := by
  have ha := hasDerivAt_tiltedDirectional_line ρ t hq (v + z) w
  have hb := (hasDerivAt_tiltedDirectional_line ρ t hq v w).add
    (hasDerivAt_tiltedDirectional_line ρ t hq z w)
  refine ha.unique (hb.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_mem_strictPauliDomain_line hq w] with s hs
  change tiltedDirectionalLinear ρ t hs (v + z) =
    tiltedDirectionalLinear ρ t hs v + tiltedDirectionalLinear ρ t hs z
  exact (tiltedDirectionalLinear ρ t hs).map_add v z

theorem tiltedSecondDirectional_smul_first (ρ : Operator) (t : ℝ) {q : Coord}
    (hq : q ∈ strictDomain pauliBasis) (c : ℝ) (v w : Coord) :
    tiltedSecondDirectional ρ t q (c • v) w = c * tiltedSecondDirectional ρ t q v w := by
  have ha := hasDerivAt_tiltedDirectional_line ρ t hq (c • v) w
  have hb := (hasDerivAt_tiltedDirectional_line ρ t hq v w).const_mul c
  refine ha.unique (hb.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_mem_strictPauliDomain_line hq w] with s hs
  change tiltedDirectionalLinear ρ t hs (c • v) = c • tiltedDirectionalLinear ρ t hs v
  exact (tiltedDirectionalLinear ρ t hs).map_smul c v

noncomputable def tiltedHessianLinear (ρ : Operator) (t : ℝ) {q : Coord}
    (hq : q ∈ strictDomain pauliBasis) : Coord →ₗ[ℝ] Coord where
  toFun w i := tiltedSecondDirectional ρ t q (Pi.single i 1) w
  map_add' w z := by
    funext i
    change tiltedSecondDirectional ρ t q (Pi.single i 1) (w + z) =
      tiltedSecondDirectional ρ t q (Pi.single i 1) w +
        tiltedSecondDirectional ρ t q (Pi.single i 1) z
    calc
      _ = tiltedSecondDirectional ρ t q (w + z) (Pi.single i 1) :=
        tiltedSecondDirectional_symm ρ t q _ _
      _ = _ := by
        rw [tiltedSecondDirectional_add_first ρ t hq,
          tiltedSecondDirectional_symm ρ t q w, tiltedSecondDirectional_symm ρ t q z]
  map_smul' c w := by
    funext i
    change tiltedSecondDirectional ρ t q (Pi.single i 1) (c • w) =
      c * tiltedSecondDirectional ρ t q (Pi.single i 1) w
    calc
      _ = tiltedSecondDirectional ρ t q (c • w) (Pi.single i 1) :=
        tiltedSecondDirectional_symm ρ t q _ _
      _ = _ := by
        rw [tiltedSecondDirectional_smul_first ρ t hq,
          tiltedSecondDirectional_symm ρ t q w]

theorem tiltedSecondDirectional_eq_dot_hessian (ρ : Operator) (t : ℝ)
    {q : Coord} (hq : q ∈ strictDomain pauliBasis) (v w : Coord) :
    tiltedSecondDirectional ρ t q v w = dot (tiltedHessianLinear ρ t hq w) v := by
  classical
  let L : Coord →ₗ[ℝ] ℝ :=
    { toFun := fun z => tiltedSecondDirectional ρ t q z w
      map_add' := fun a b => tiltedSecondDirectional_add_first ρ t hq a b w
      map_smul' := fun c z => by
        simpa only [RingHom.id_apply, smul_eq_mul] using
          tiltedSecondDirectional_smul_first ρ t hq c z w }
  have hv : v = ∑ i : Fin 15, v i • (Pi.single i (1 : ℝ) : Coord) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi.symm, mul_zero]
    · simp
  change L v = _
  calc
    L v = L (∑ i : Fin 15, v i • (Pi.single i 1 : Coord)) := congrArg L hv
    _ = _ := by
      rw [map_sum]
      unfold dot
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      change v i * tiltedSecondDirectional ρ t q (Pi.single i 1) w =
        tiltedSecondDirectional ρ t q (Pi.single i 1) w * v i
      exact mul_comm _ _

theorem tiltedHessianLinear_injective {ρ : Operator} (hρ : ρ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {q : Coord} (hq : q ∈ strictDomain pauliBasis) :
    Function.Injective (tiltedHessianLinear ρ t hq) := by
  intro v w he
  by_contra hvw
  have hn : v - w ≠ 0 := sub_ne_zero.mpr hvw
  have hz : tiltedHessianLinear ρ t hq (v - w) = 0 := by rw [map_sub, he, sub_self]
  have hp := tiltedSecondDirectional_diagonal_pos hρ ht hq hn
  rw [tiltedSecondDirectional_eq_dot_hessian ρ t hq, hz] at hp
  simpa [dot] using hp

end Vienna08
