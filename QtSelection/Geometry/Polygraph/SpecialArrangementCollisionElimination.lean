import QtSelection.Geometry.Polygraph.OneActiveEliminationRestriction
import QtSelection.Geometry.Polygraph.OneCollisionRadical
import QtSelection.Geometry.Polygraph.SpecialArrangementCollisionSupport
import QtSelection.Geometry.Polygraph.SpecialArrangementPairComparison
import QtSelection.Geometry.Polygraph.SpecialArrangementRelabel

/-!
# Exact elimination on the one-collision open

Haiman's §4.9.5 follows from a separator for the grouped family at each prime,
the split calculation with two active labels, and a change back to the original
ordering. The resulting comparison is on the same vertical localizations
used to descend the bases of all special arrangements.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

section Group

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing K ι κ
local notation "group" => oneActiveGrouping α (Fin 2) ∘ e
set_option hygiene true

variable (K : Type*) [Field K] (ι κ α : Type*) [Finite ι] [Finite κ] [DecidableEq ι]
variable (e : ι ≃ α ⊕ Fin 2)

/-- At a prime separating the singleton original groups and one two-label
group, the actual partial elimination ideal equals the actual arranged ideal. -/
theorem specialArrangement_partialEliminationIdeal_atPrime_eq_of_oneActiveGroup
    (P : Ideal A) [P.IsPrime]
    (hSep : ∀ ⦃i j : ι⦄, group i ≠ group j →
      originalCoordinates K ι κ (X (i, true) - X (j, true)) ∉ P)
    (m : ℕ) (original : Finset ι) (added : Finset κ) :
    (partialEliminationIdeal (specialArrangementIdeal K ι κ original added) m).map
      (algebraMap A (Localization.AtPrime P)) =
      (arrangementIdeal K ι κ m original added).map (algebraMap A (Localization.AtPrime P)) := by
  classical
  apply le_antisymm (Ideal.map_mono (specialArrangement_partialEliminationIdeal_le K ι κ m original added))
  obtain ⟨f, hf⟩ := exists_sectionAtPrime K ι κ P
  obtain ⟨z, hzP, hz⟩ := exists_supported_on_group_atPrime K ι κ (α ⊕ Unit) group P hSep f hf
  let u := algebraMap A (Localization.AtPrime P)
  have hUnit : IsUnit (u z) := IsLocalization.map_units _ (⟨z, hzP⟩ : P.primeCompl)
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change u a ∈ (partialEliminationIdeal (specialArrangementIdeal K ι κ original added) m).map u
  apply (Ideal.unit_mul_mem_iff_mem _ hUnit).mp
  rw [← map_mul]
  apply Ideal.mem_map_of_mem
  let g := group ∘ f
  let β := OutsideAdded g
  let τ := InsideAdded g
  let d : κ ≃ β ⊕ τ := splitGroupedAdded g
  let h : β → α := groupedOutsideValue g
  let O := original.map e.toEmbedding
  let S := added.map d.toEmbedding
  let E := polygraphRelabelEquiv K κ e d
  apply mem_specialArrangement_partialEliminationIdeal_of_polygraphRelabel K e d original added
  change E (z * a) ∈ partialEliminationIdeal (specialArrangementIdeal K (α ⊕ Fin 2) (β ⊕ τ) O S) m
  have ha' : E a ∈ arrangementIdeal K (α ⊕ Fin 2) (β ⊕ τ) m O
      (oneActiveAddedLabels β τ S.toLeft S.toRight) := by
    rw [addedLabels_form_split,
      ← map_arrangementIdeal_polygraphRelabelEquiv K κ e d m original added]
    exact Ideal.mem_map_of_mem (E.toRingHom) ha
  have hz' : ∀ f' : β ⊕ τ → α ⊕ Fin 2, f' ∉ oneActiveFamily α (Fin 2) β τ h →
      restrict K (α ⊕ Fin 2) (β ⊕ τ) f' (E z) = 0 := by
    intro f' hf'
    let f₀ := e.symm ∘ f' ∘ d
    have he : e ∘ f₀ ∘ d.symm = f' := by
      funext j
      simp [f₀]
    have hf₀ : group ∘ f₀ ≠ g := by
      intro hfEq
      apply hf'
      rw [← he]
      exact (oneActiveFamily_relabel_membership e g f₀).mp hfEq
    rw [← he, restrict_polygraphRelabelEquiv, hz f₀ hf₀, map_zero]
  rw [map_mul]
  simpa only [addedLabels_form_split] using
    mul_mem_specialArrangement_partialEliminationIdeal_of_supported_on_oneActiveFamily
      K α β τ h S.toLeft S.toRight m O (E a) (E z) ha' hz'

end Group

section VerticalComparison

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [Fintype κ] [LinearOrder ι]
variable (l r : ι)

/-- The special-arrangement elimination comparison holds on every vertical
open with one omitted pair. -/
theorem specialArrangementEliminationComparison_some (original : Finset ι) (added : Finset κ) :
    specialArrangementEliminationComparison K ι κ original added
      (Localization.Away (verticalOpenDenominator K ι (some (l, r)))) := by
  apply specialArrangementEliminationComparison_some_of_atPrime_eq K ι κ l r original added
  intro P _ hlr hOut _ _ d
  let e := splitOriginalPair l r hlr.ne
  let g := oneActiveGrouping _ (Fin 2) ∘ e
  have hPair : g l = g r := by simp [g, e, oneActiveGrouping]
  apply specialArrangement_partialEliminationIdeal_atPrime_eq_of_oneActiveGroup K ι κ _ e P _
    (d + 1) original added
  intro i j hne
  apply hOut (fun h ↦ hne (congrArg g h))
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact hne hPair
  · exact hne hPair.symm

end VerticalComparison

end QtSelection.Geometry.Polygraph
