import QtSelection.Geometry.Character.KoszulScalarResolution

/-!
# Bounds on the degrees of an ordered Koszul complex
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace QtSelection.Geometry.Koszul

universe u

variable (B : Type u) [CommRing B]

theorem subsingleton_grade_of_card_lt {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} (hp : Fintype.card ι < p) : Subsingleton (grade B ι p) := by
  have hEmpty : IsEmpty {s : Finset ι // s.card = p} := ⟨fun s ↦
    (not_le_of_gt hp) (s.property ▸ Finset.card_le_univ s.val)⟩
  exact ⟨fun x y ↦ (gradeBasis B ι p).repr.injective (Subsingleton.elim _ _)⟩

variable (K : Type u) [Field K] [Algebra K B]
variable {n : ℕ} (a : Fin n → B)

/-- The terms of a restricted Koszul complex over a finite coefficient
algebra are finite-dimensional over the ground field. -/
theorem finite_scalarComplex_term [Module.Finite K B] (p : ℕ) :
    Module.Finite K ((scalarComplex K a).X p) := by
  let V := (scalarComplex K a).X p
  let : Module B V := inferInstanceAs (Module B (grade B (KoszulFin.{u} n) p))
  let : IsScalarTower K B V := IsScalarTower.of_compHom K B V
  let : Module.Finite B V := inferInstanceAs (Module.Finite B (grade B (KoszulFin.{u} n) p))
  exact Module.Finite.trans B V

/-- The differential above the last exterior degree is zero. -/
theorem scalarComplex_top_d : (scalarComplex K a).d (n + 1) n = 0 := by
  have hn : Fintype.card (KoszulFin.{u} n) < n + 1 := by simp [KoszulFin]
  let : Subsingleton ((scalarComplex K a).X (n + 1)) := subsingleton_grade_of_card_lt B hn
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [Subsingleton.elim x 0, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- Koszul homology vanishes above the last exterior degree. -/
theorem isZero_scalarComplex_homology_of_lt {p : ℕ} (hp : n < p) :
    IsZero ((scalarComplex K a).homology p) := by
  have h : Fintype.card (KoszulFin.{u} n) < p := by simpa [KoszulFin] using hp
  let : Subsingleton ((scalarComplex K a).X p) := subsingleton_grade_of_card_lt B h
  have hz : IsZero ((scalarComplex K a).X p) := ModuleCat.isZero_of_subsingleton _
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ hz

end QtSelection.Geometry.Koszul
