module
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section
open Polynomial
open scoped PowerSeries
namespace Vienna08
set_option maxHeartbeats 1800000

variable {E : Type*} [Field E]

theorem powerSeries_hensel_simple_root (p : E⟦X⟧[X]) (hm : p.Monic) (x : E)
    (hx : p.eval₂ PowerSeries.constantCoeff x=0)
    (hD : p.derivative.eval₂ PowerSeries.constantCoeff x≠0) :
    ∃ y : E⟦X⟧, p.eval y=0 ∧ PowerSeries.constantCoeff y=x := by
  let I : Ideal (E⟦X⟧) := Ideal.span {PowerSeries.X}
  let y₀ := PowerSeries.C x
  have hI : I = RingHom.ker (PowerSeries.constantCoeff (R:=E)) :=
    PowerSeries.maximalIdeal_eq_span_X.symm.trans PowerSeries.ker_coeff_eq_max_ideal.symm
  have he : p.eval y₀ ∈ I := by
    rw [hI,RingHom.mem_ker,← Polynomial.eval₂_at_apply]
    simpa only [y₀,PowerSeries.constantCoeff_C] using hx
  have hd : IsUnit (Ideal.Quotient.mk I (p.derivative.eval y₀)) := by
    apply IsUnit.map
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← Polynomial.eval₂_at_apply]
    simpa only [y₀,PowerSeries.constantCoeff_C] using (isUnit_iff_ne_zero.mpr hD)
  obtain ⟨y,hy,hr⟩ := HenselianRing.is_henselian (R:=E⟦X⟧) (I:=I) p hm y₀ he hd
  rw [hI,RingHom.mem_ker,map_sub] at hr
  exact ⟨y,hy,(sub_eq_zero.mp hr).trans (PowerSeries.constantCoeff_C x)⟩

variable {L : Type*} [Field L] [CharZero L] [Algebra L E] [FiniteDimensional L E] [Algebra.IsSeparable L E]

/-- A base orbit in formal power series, reducing to the base inclusion
at the special parameter, extends to any finite separable field
extension by lifting a simple primitive root. -/
theorem formalOrbit_lift_separable (σ : L →+* E⟦X⟧)
    (hσ : ∀ a, PowerSeries.constantCoeff (σ a) = algebraMap L E a) :
    ∃ e : E →+* E⟦X⟧, (∀ a : L,e (algebraMap L E a)=σ a) ∧
      ∀ b : E, PowerSeries.constantCoeff (e b)=b := by
  letI : Algebra L E⟦X⟧ := σ.toAlgebra
  let pb := Field.powerBasisOfFiniteOfSeparable L E
  let p := minpoly L pb.gen
  let q := p.map σ
  have hq : q.Monic := (minpoly.monic pb.isIntegral_gen).map _
  have hqR : q.eval₂ PowerSeries.constantCoeff pb.gen=0 := by
    rw [show q=p.map σ from rfl,eval₂_map,
      show (PowerSeries.constantCoeff (R:=E)).comp σ = algebraMap L E from RingHom.ext hσ]
    exact minpoly.aeval L pb.gen
  have hqD : q.derivative.eval₂ PowerSeries.constantCoeff pb.gen≠0 := by
    rw [show q=p.map σ from rfl,derivative_map,eval₂_map,
      show (PowerSeries.constantCoeff (R:=E)).comp σ = algebraMap L E from RingHom.ext hσ]
    exact (minpoly.irreducible pb.isIntegral_gen).separable.aeval_derivative_ne_zero (minpoly.aeval L pb.gen)
  obtain ⟨w,hw,hw₀⟩ := powerSeries_hensel_simple_root q hq pb.gen hqR hqD
  have h : aeval w (minpoly L pb.gen)=0 := by
    rw [aeval_def, ← Polynomial.eval_map]
    exact hw
  let e := pb.lift w h
  let red : E⟦X⟧ →ₐ[L] E :=
    { __ := PowerSeries.constantCoeff
      commutes' := hσ }
  have he : red.comp e = AlgHom.id L E := by
    apply pb.algHom_ext
    simp only [AlgHom.comp_apply,AlgHom.id_apply,e,PowerBasis.lift_gen]
    exact hw₀
  exact ⟨e.toRingHom,e.commutes,fun b => congrFun (congrArg DFunLike.coe he) b⟩

end Vienna08
