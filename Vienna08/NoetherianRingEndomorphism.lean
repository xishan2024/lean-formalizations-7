module
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section
namespace Vienna08
variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- Surjective endomorphisms of Noetherian rings are injective, despite
not necessarily being linear over the whole ring. -/
theorem noetherian_ringEnd_injective_of_surjective (f : R →+* R)
    (hf : Function.Surjective f) : Function.Injective f := by
  let iter : ℕ → R →+* R := Nat.rec (RingHom.id R) (fun _ g => f.comp g)
  have hiter (n : ℕ) : ⇑(iter n) = f^[n] := by
    induction n with
    | zero => rfl
    | succ n hn =>
      funext a
      change f (iter n a) = _
      rw [Function.iterate_succ_apply',congrFun hn a]
  let chain : ℕ →o Submodule R R :=
    { toFun := fun n => RingHom.ker (iter n)
      monotone' := monotone_nat_of_le_succ (fun n x hx => by
        have hp : iter n x = 0 := RingHom.mem_ker.mp hx
        apply RingHom.mem_ker.mpr
        change f (iter n x) = 0
        rw [hp,map_zero]) }
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  have hstable : chain n = chain (n+1) := hn _ (Nat.le_succ n)
  have h0 (x : R) (hx : f x = 0) : x = 0 := by
    obtain ⟨y,hy⟩ := hf.iterate n x
    have hys : y ∈ chain (n+1) := by
      change y ∈ RingHom.ker (iter (n+1))
      apply RingHom.mem_ker.mpr
      change f (iter n y)=0
      rw [congrFun (hiter n) y,hy,hx]
    rw [← hstable] at hys
    change y ∈ RingHom.ker (iter n) at hys
    have he := RingHom.mem_ker.mp hys
    rwa [congrFun (hiter n) y,hy] at he
  intro x y hxy
  apply sub_eq_zero.mp
  apply h0
  rw [map_sub,hxy,sub_self]

#print axioms noetherian_ringEnd_injective_of_surjective
end Vienna08
