module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Algebra.Basic

/-!
# Finite stable spans under a finite coefficient algebra
-/

noncomputable section

@[expose] public section

namespace QtSelection.Algebra

variable {R S A M : Type*} [CommRing R] [CommRing S] [CommRing A]
  [AddCommGroup M] [Module S M] (ρ : A →+* Module.End S M) {ι : Type*} (v : ι → M)

/-- The span of a finite family after allowing the action of a finite
coefficient algebra. -/
def finiteEquivariantSpan : Submodule S M :=
  Submodule.span S (Set.range fun p : A × ι ↦ ρ p.1 (v p.2))

theorem mem_finiteEquivariantSpan (i : ι) : v i ∈ finiteEquivariantSpan ρ v := by
  apply Submodule.subset_span
  exact ⟨(1, i), by simp⟩

theorem finiteEquivariantSpan_stable (a : A) {x : M} (hx : x ∈ finiteEquivariantSpan ρ v) :
    ρ a x ∈ finiteEquivariantSpan ρ v := by
  refine (Submodule.span_le (p := (finiteEquivariantSpan ρ v).comap (ρ a))).mpr ?_ hx
  rintro _ ⟨⟨b, i⟩, rfl⟩
  exact Submodule.subset_span ⟨(a * b, i), by simp only [map_mul, Module.End.mul_apply]⟩

variable [Algebra R S] [Algebra R A] [Module.Finite R A] [Finite ι]

theorem finiteEquivariantSpan_fg
    (hρ : ∀ (r : R) (x : M), ρ (algebraMap R A r) x = algebraMap R S r • x) :
    (finiteEquivariantSpan ρ v).FG := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := A)
  let w : s × ι → M := fun p ↦ ρ p.1 (v p.2)
  have hSpan : Submodule.span S (Set.range w) = finiteEquivariantSpan ρ v := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨b, i⟩, rfl⟩
      exact Submodule.subset_span ⟨(b, i), rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨b, i⟩, rfl⟩
      have hb : b ∈ Submodule.span R (s : Set A) := hs ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun b _ ↦ ρ b (v i) ∈ Submodule.span S (Set.range w))
        (fun x hx ↦ Submodule.subset_span ⟨(⟨x, hx⟩, i), rfl⟩) ?_ ?_ ?_ hb
      · simp
      · intro x y _ _ hx hy
        simpa only [map_add, LinearMap.add_apply] using (Submodule.span S (Set.range w)).add_mem hx hy
      · intro r x _ hx
        rw [Algebra.smul_def, map_mul, Module.End.mul_apply, hρ]
        exact (Submodule.span S (Set.range w)).smul_mem (algebraMap R S r) hx
  rw [← hSpan]
  exact Submodule.fg_span (Set.toFinite _)

end QtSelection.Algebra
