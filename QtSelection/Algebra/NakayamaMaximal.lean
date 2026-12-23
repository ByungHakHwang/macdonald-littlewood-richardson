import Mathlib.RingTheory.Nakayama

/-!
# Membership in a submodule from maximal-ideal reductions
-/

namespace QtSelection

open scoped Pointwise

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A finite submodule is contained in another submodule when every reduction
modulo a maximal ideal has that containment, using the ideal multiple of
the finite submodule in each reduction. -/
theorem submodule_le_of_le_sup_smul_maximal (N P : Submodule R M) (hP : P.FG)
    (h : ∀ (m : Ideal R), m.IsMaximal → P ≤ N ⊔ m • P) : P ≤ N := by
  let I : Ideal R :=
    { carrier := {r : R | ∀ x ∈ P, r • x ∈ N}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb x hx
        rw [add_smul]
        exact N.add_mem (ha x hx) (hb x hx)
      smul_mem' := by
        intro a b hb x hx
        change (a * b) • x ∈ N
        rw [mul_smul]
        exact N.smul_mem a (hb x hx) }
  have hI : I = ⊤ := by
    by_contra hIt
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hIt
    obtain ⟨r, hr, hsr⟩ :=
      Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hP le_rfl (h m hm)
    have hrI : r ∈ I := fun x hx ↦ hsr (Submodule.smul_mem_pointwise_smul x r P hx)
    have hOne : 1 ∈ m := by
      simpa only [sub_sub_cancel] using m.sub_mem (hIm hrI) hr
    exact hm.ne_top (m.eq_top_of_isUnit_mem hOne isUnit_one)
  have hOne : (1 : R) ∈ I := by
    rw [hI]
    trivial
  intro x hx
  have hh : (1 : R) • x ∈ N := hOne x hx
  simpa only [one_smul] using hh

end QtSelection
