module
public import Vienna08.LowRankBellHadamard
public import Vienna08.LowRankBellFaceEntropy

@[expose] public section
open Matrix Set Filter
open scoped Topology
namespace Vienna08
set_option maxRecDepth 3500
set_option maxHeartbeats 1300000

abbrev LowRankBellGradientParameter := ℝ × (Coord × Coord)
noncomputable abbrev lowRank_bellEntropyGrad := fderiv ℝ (entropyObjective lowRankBellInput)

noncomputable def lowRankBellGradientDomain : Set LowRankBellGradientParameter :=
   {p | p.2.1 ∈ positivePauliDomain ∧ p.2.1+p.1 • p.2.2 ∈ positivePauliDomain}

theorem lowRankBell_gradient_domain_open : IsOpen lowRankBellGradientDomain :=
  (positivePauliDomain_open.preimage (continuous_fst.comp continuous_snd)).inter
    (positivePauliDomain_open.preimage (by fun_prop))

/-- The actual entropy gradient of the Bell input has a C¹ desingularized
difference, jointly in parameter, basepoint, and perturbation. -/
theorem lowRankBell_entropy_gradient_division :
    ∃ H : LowRankBellGradientParameter → Coord →L[ℝ] ℝ,
      ContDiffOn ℝ 1 H lowRankBellGradientDomain ∧
      (∀ p ∈ lowRankBellGradientDomain,
        p.1 • H p = lowRank_bellEntropyGrad (p.2.1+p.1 • p.2.2) -
          lowRank_bellEntropyGrad p.2.1) ∧
      (∀ z w, z ∈ positivePauliDomain → H (0,z,w) =
        fderiv ℝ lowRank_bellEntropyGrad z w) := by
  let F := fun p : LowRankBellGradientParameter => lowRank_bellEntropyGrad (p.2.1+p.1 • p.2.2)
  have hC : ContDiffOn ℝ 3 (entropyObjective lowRankBellInput) positivePauliDomain := by
    intro q hq
    exact (lowRank_entropyObjective_analyticAt_positive _ hq).contDiffAt.contDiffWithinAt
  have hg : ContDiffOn ℝ 2 lowRank_bellEntropyGrad positivePauliDomain :=
    hC.fderiv_of_isOpen positivePauliDomain_open (by norm_num)
  have hF : ContDiffOn ℝ 2 F lowRankBellGradientDomain := by
    exact hg.comp (by fun_prop) (fun p hp => hp.2)
  have hs : ∀ p ∈ lowRankBellGradientDomain, ∀ t ∈ Icc (0:ℝ) 1,
      (t*p.1,p.2) ∈ lowRankBellGradientDomain := by
    intro p hp t ht
    refine ⟨hp.1, ?_⟩
    have hh := positivePauliDomain_convex hp.1 hp.2 (sub_nonneg.mpr ht.2) ht.1
      (show 1-t+t=1 by ring)
    have hEq : (1-t) • p.2.1 + t • (p.2.1+p.1 • p.2.2) = p.2.1+(t*p.1) • p.2.2 := by
      rw [smul_add,smul_smul,← add_assoc,← add_smul,show 1-t+t=1 by ring,one_smul]
    exact hEq ▸ hh
  obtain ⟨H,hH,hQ,h0⟩ := lowRank_hadamard_C1 lowRankBell_gradient_domain_open hs hF
  refine ⟨H,hH,?_,?_⟩
  · intro p hp
    simpa [F] using hQ p hp
  · intro z w hz
    have hp : (0,z,w) ∈ lowRankBellGradientDomain := ⟨hz,by simpa using hz⟩
    rw [h0 (z,w) hp]
    have hd := ((hg.differentiableOn (by norm_num)) z hz).differentiableAt
      (positivePauliDomain_open.mem_nhds hz)
    have hA : HasFDerivAt (fun p : LowRankBellGradientParameter => p.2.1+p.1 • p.2.2)
        ((ContinuousLinearMap.fst ℝ Coord Coord).comp
          (ContinuousLinearMap.snd ℝ ℝ (Coord × Coord)) +
          (ContinuousLinearMap.fst ℝ ℝ (Coord × Coord)).smulRight w) (0,z,w) := by
      convert (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0:ℝ),z,w))).fst.add
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0:ℝ),z,w))).smul
          (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0:ℝ),z,w))).snd) using 1
      all_goals simp only [Prod.fst,Prod.snd,zero_smul,zero_add]
    have hd' : HasFDerivAt lowRank_bellEntropyGrad (fderiv ℝ lowRank_bellEntropyGrad z)
        ((fun p : LowRankBellGradientParameter => p.2.1+p.1 • p.2.2) (0,z,w)) := by
      simpa using hd.hasFDerivAt
    change fderiv ℝ (lowRank_bellEntropyGrad ∘
      (fun p : LowRankBellGradientParameter => p.2.1+p.1 • p.2.2)) (0,z,w) (1,0) = _
    rw [(hd'.comp (0,z,w) hA).fderiv]
    simp [ContinuousLinearMap.smulRight_apply]

#print axioms lowRankBell_entropy_gradient_division
end Vienna08
