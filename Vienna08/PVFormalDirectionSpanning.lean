module
public import Vienna08.PVActualTangentGroup
public import Vienna08.PVFormalArcRealization
public import Vienna08.MatrixTangentRationalArcs
public import Vienna08.RelativeDerivationGeneratedExt

@[expose] public section
open Matrix
open scoped PowerSeries LaurentSeries RatFunc TensorProduct Differential
namespace Vienna08

variable {F E I : Type*} [Field F] [Field E] [CharZero F] [Algebra ℂ F] [Algebra F E]
  [Algebra ℂ E] [IsScalarTower ℂ F E] [Algebra ℂ (E ⊗[F] E)] [Fintype I] [DecidableEq I]
  [Differential F] [Differential E] [DifferentialAlgebra F E] [Algebra.EssFiniteType F E]

def PVFormalDifferentialVelocity (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    [Differential E] (v : Derivation ℤ E E) : Prop :=
  ∃ a : E →+* E⟦X⟧,
    (∀ x : E, PowerSeries.constantCoeff (a x)=x) ∧
    (∀ b : F,a (algebraMap F E b)=PowerSeries.C (algebraMap F E b)) ∧
    (∀ x : E, formalCoefficientDerivation Differential.deriv (a x)=a x′) ∧
    (∀ x : E, IsAlgebraic (RatFunc E) (a x : E⸨X⸩)) ∧
    (∀ x : E, PowerSeries.coeff 1 (a x)=v x)

theorem PVFormallyDifferentialVelocity_base_zero {v : Derivation ℤ E E}
    (hv : PVFormalDifferentialVelocity F v) (b : F) : v (algebraMap F E b)=0 := by
  obtain ⟨a,h0,hF,hD,hA,hv⟩ := hv
  rw [← hv,hF]
  simp

/-- Every relative derivation of a genuine finitely generated fundamental
matrix field is spanned by centered algebraic differential arcs. -/
theorem PV_formalDifferentialVelocity_spans (A : Matrix I I F) (Y Yinv : Matrix I I E)
    (hL : Y*Yinv=1) (hR : Yinv*Y=1)
    (hY : differentialMatrix Differential.deriv Y = A.map (algebraMap F E)*Y)
    (hgen : IntermediateField.adjoin F (Set.range fun k : I×I => Y k.1 k.2)=⊤)
    (hc : ∀ x : E, x′=0 → x ∈ (algebraMap ℂ E).range)
    (hc₀ : ∀ c : ℂ, (algebraMap ℂ E c)′=0)
    (hK : algebraMap ℂ (E ⊗[F] E) =
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E).toRingHom.comp (algebraMap ℂ E))
    (d : Derivation ℤ E E) (hd : ∀ a : F,d (algebraMap F E a)=0) :
    d ∈ Submodule.span E {v : Derivation ℤ E E | PVFormalDifferentialVelocity F v} := by
  classical
  let S := Submodule.span E {v : Derivation ℤ E E | PVFormalDifferentialVelocity F v}
  let V := Yinv.map (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E) *
    Y.map (Algebra.TensorProduct.includeRight : E →ₐ[F] E ⊗[F] E)
  let G := ratioPolynomialPointSet V
  let L : Derivation ℤ E E →ₗ[E] Matrix I I E :=
    { toFun := fun d => differentialMatrix d Y
      map_add' := by intro d₁ d₂; rfl
      map_smul' := by intro c d; rfl }
  let g := algebraMap ℂ E
  obtain ⟨h1,hG,B,a,U,hU,hvel⟩ := PV_actual_tangent_group A Y Yinv hL hR hY hgen hc hK d hd
  have realize (W : Matrix I I E⟦X⟧) (hW : matrixRationalFormalDirection G W) :
      ∃ v : Derivation ℤ E E, v ∈ S ∧ L v = Y*formalMatrixFirst W := by
    have hWP (p : MvPolynomial (I×I) ℂ)
        (hp : p.eval₂ (algebraMap ℂ (E ⊗[F] E)) (fun k : I×I => V k.1 k.2)=0) :
        p ∈ matrixPolynomialVanishing G := fun P hP => hP.2 p hp
    obtain ⟨f,hf,hb,hD,hA,hj⟩ :=
      PV_formalArc_realize A Y Yinv hL hR hY hgen hc hK W hW.1 hW.2.1 hW.2.2.1
        (fun p hp => hW.2.2.2 p (hWP p hp))
    let v := formalFirstCoefficientDerivation f hf
    refine ⟨v,Submodule.subset_span ⟨f,hf,hb,hD,hA,fun _ => rfl⟩,?_⟩
    exact hj
  have ll (M : Matrix I I ℂ) (hM : matrixPolynomialTangent G M) :
      ∃ v : Derivation ℤ E E, v ∈ S ∧ L v=Y*M.map g := by
    obtain ⟨W,J,b,X,hW,hX,hM'⟩ := matrixTangent_rationalFormals hc₀ G h1 hG M hM
    obtain ⟨v,hv,hvL⟩ := realize W hW
    have hxAlla (j : ↥J) : ∃ v : Derivation ℤ E E, v ∈ S ∧ L v = Y*formalMatrixFirst (X j.val) :=
      realize (X j.val) (hX j.val j.property)
    choose q hq hqL using hxAlla
    let w := v + ∑ j : ↥J, (g (b j.val)) • q j
    refine ⟨w,S.add_mem hv (S.sum_mem fun j _ => S.smul_mem _ (hq j)),?_⟩
    simp only [w,map_add,map_sum,map_smul,hvL,hqL]
    rw [hM',Matrix.mul_add,Finset.mul_sum]
    congr 1
    simpa only [Matrix.mul_smul] using (Finset.sum_coe_sort J
      (fun j => (g (b j)) • (Y*formalMatrixFirst (X j))))
  have hD (j : ↥B) : ∃ v : Derivation ℤ E E, v ∈ S ∧ L v = Y*(U j.val).map g :=
    ll (U j.val) (hU j.val)
  choose q hq hqL using hD
  let d₁ := ∑ j : ↥B, a j.val • q j
  have hd₁ : d₁ ∈ S := S.sum_mem fun j _ => S.smul_mem _ (hq j)
  have hbase (v : Derivation ℤ E E) (hv : v∈S) (b : F) : v (algebraMap F E b)=0 := by
    induction hv using Submodule.span_induction with
    | mem v hv => exact PVFormallyDifferentialVelocity_base_zero hv b
    | zero => rfl
    | add x y hx hy ihx ihy => simp [ihx,ihy]
    | smul c x hx ih => simp [ih]
  have hsame : L d = L d₁ := by
    have hh : Yinv*L d = ∑ j ∈ B, a j • (U j).map g := by
      apply Matrix.ext
      intro i j
      rw [Matrix.sum_apply]
      change (Yinv * differentialMatrix d Y) i j = ∑ r ∈ B, a r * algebraMap ℂ E (U r i j)
      exact hvel i j
    calc
      L d = Y*(Yinv*L d) := by rw [← Matrix.mul_assoc,hL,Matrix.one_mul]
      _ = L d₁ := by
        rw [hh,Finset.mul_sum]
        simp only [d₁,map_sum,map_smul,hqL,Matrix.mul_smul]
        exact (Finset.sum_coe_sort B (fun j => a j • (Y*(U j).map g))).symm
  have hEq : d=d₁ := by
    apply relativeDerivation_generatedExt (F:=F) d d₁ (Set.range fun k : I×I => Y k.1 k.2)
    · intro b
      rw [hd,hbase d₁ hd₁ b]
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      exact congrArg (fun M : Matrix I I E => M i j) hsame
    · exact hgen
  rwa [hEq]

#print axioms PV_formalDifferentialVelocity_spans
end Vienna08
