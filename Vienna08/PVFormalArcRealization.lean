module
public import Vienna08.PVGeneratedFormalMatrixArc
public import Vienna08.PVFundamentalTensorRatio
public import Vienna08.FormalDifferentialMatrixOrbitGen
public import Vienna08.FormalFirstCoefficientDerivation

@[expose] public section
open Matrix
open scoped PowerSeries LaurentSeries RatFunc TensorProduct Differential
namespace Vienna08

variable {F E I : Type*} [Field F] [Field E] [Algebra F E] [Algebra ℂ E]
  [Algebra ℂ (E ⊗[F] E)] [Fintype I] [DecidableEq I] [Differential F] [Differential E]
  [DifferentialAlgebra F E]

/-- Turn an actual rational constant-matrix orbit preserving the ratio
relations into a centered, differential, algebraic arc of the generated
field itself. -/
theorem PV_formalArc_realize
    (A : Matrix I I F) (Y Yinv : Matrix I I E) (hL : Y*Yinv=1) (hR : Yinv*Y=1)
    (hY : differentialMatrix Differential.deriv Y = A.map (algebraMap F E)*Y)
    (hgen : IntermediateField.adjoin F (Set.range fun k : I×I => Y k.1 k.2)=⊤)
    (hc : ∀ x : E, x′=0 → x ∈ (algebraMap ℂ E).range)
    (hK : algebraMap ℂ (E ⊗[F] E) =
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E).toRingHom.comp (algebraMap ℂ E))
    (W : Matrix I I E⟦X⟧) (hW : formalMatrixConst W=1)
    (hRational : formalMatrixRational W)
    (hWD : ∀ i j, formalCoefficientDerivation Differential.deriv (W i j)=0)
    (hWP : ∀ p : MvPolynomial (I×I) ℂ, p.eval₂ (algebraMap ℂ (E ⊗[F] E))
      (fun k : I×I => (Yinv.map (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E) *
        Y.map (Algebra.TensorProduct.includeRight : E →ₐ[F] E ⊗[F] E)) k.1 k.2)=0 →
      p.eval₂ ((PowerSeries.C : E →+* E⟦X⟧).comp (algebraMap ℂ E))
      (fun k : I×I => W k.1 k.2)=0) :
    ∃ (a : E →+* E⟦X⟧),
      (∀ x : E, PowerSeries.constantCoeff (a x)=x) ∧
      (∀ b : F,a (algebraMap F E b)=PowerSeries.C (algebraMap F E b)) ∧
      (∀ x : E, formalCoefficientDerivation Differential.deriv (a x)=a x′) ∧
      (∀ x : E, IsAlgebraic (RatFunc E) (a x : E⸨X⸩)) ∧
      Y.map (fun x => PowerSeries.coeff 1 (a x)) = Y*formalMatrixFirst W := by
  let l : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeLeft
  let r : E →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.includeRight
  let V := Yinv.map l * Y.map r
  let Z := Y.map (PowerSeries.C : E →+* E⟦X⟧)*W
  have hz : formalMatrixConst Z = Y := by simp [Z,formalMatrixConst_mul,hW]
  obtain ⟨D,hD,hDV⟩ := PV_fundamental_tensor_ratio_constant A Y Yinv hL hR hY
  letI : Differential (E ⊗[F] E) := ⟨D⟩
  letI : DifferentialAlgebra E (E ⊗[F] E) := ⟨fun x => (hD x).1⟩
  have hlr : (algebraMap E (E ⊗[F] E)).comp (algebraMap F E) = r.toRingHom.comp (algebraMap F E) :=
    RingHom.ext (fun x => (l.commutes x).trans (r.commutes x).symm)
  have hV : Y.map (algebraMap E (E ⊗[F] E))*V = Y.map r := by
    have h := congrArg (Matrix.map · l.toRingHom) hL
    rw [Matrix.map_mul,Matrix.map_one] at h <;> try simp
    change Y.map l * (Yinv.map l * Y.map r) = Y.map r
    rw [← Matrix.mul_assoc,show Y.map l*Yinv.map l=1 from h,Matrix.one_mul]
  have hcV (i j : I) : Differential.deriv (V i j)=0 :=
    congrArg (fun M : Matrix I I (E ⊗[F] E) => M i j) hDV
  let Aℂ : Algebra ℂ E⟦X⟧ := ((PowerSeries.C : E →+* E⟦X⟧).comp (algebraMap ℂ E)).toAlgebra
  letI := Aℂ
  have hT := IsScalarTower.of_algebraMap_eq' (R:=ℂ) (S:=E) (A:=E⟦X⟧) rfl
  have hB := IsScalarTower.of_algebraMap_eq' (R:=ℂ) (S:=E) (A:=E ⊗[F] E) hK
  obtain ⟨e,he0,heF,heY⟩ := generated_formal_orbit_arc (K:=F) (E:=E)
    (fun k : I×I => Y k.1 k.2) (fun k : I×I => Z k.1 k.2)
    (fun k => congrArg (fun M : Matrix I I E => M k.1 k.2) hz)
    (fun p hp => @matrixRelation_specialization_of_constant_ratio ℂ F E (E ⊗[F] E) E⟦X⟧ I
        _ _ _ _ _ _ _ _ _ _ _ _ hB hT _ _ _ r.toRingHom hlr Y V W hV hcV hc hWP p hp)
  let L := IntermediateField.adjoin F (Set.range fun k : I×I => Y k.1 k.2)
  let j : L ≃ₐ[F] E := (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  let a : E →+* E⟦X⟧ := e.comp j.symm.toRingHom
  have h0 (x : E) : PowerSeries.constantCoeff (a x)=x := he0 (j.symm x) |>.trans (j.apply_symm_apply x)
  have hb (b : F) : a (algebraMap F E b)=PowerSeries.C (algebraMap F E b) := by
    change e (j.symm (algebraMap F E b)) = _
    rw [j.symm.commutes]
    exact heF b
  have ha : Y.map a = Z := by
    apply Matrix.ext
    intro i j'
    let x : L := ⟨Y i j', IntermediateField.subset_adjoin F _ ⟨(i,j'),rfl⟩⟩
    have hh : j.symm (Y i j') = x := j.symm_apply_eq.mpr rfl
    change e (j.symm (Y i j')) = Z i j'
    rw [hh]
    exact heY (i,j')
  refine ⟨a,h0,hb,formal_matrixOrbit_differential Y A W hY hWD a hb ha hgen,
    formal_matrixOrbit_algebraic Y W hRational a hb ha hgen,?_⟩
  change formalMatrixFirst (Y.map a) = _
  rw [ha,show Z = Y.map (PowerSeries.C : E →+* E⟦X⟧)*W from rfl,
    formalMatrixFirst_mul,formalMatrixFirst_C,formalMatrixConst_C,Matrix.zero_mul,zero_add]

#print axioms PV_formalArc_realize
end Vienna08
