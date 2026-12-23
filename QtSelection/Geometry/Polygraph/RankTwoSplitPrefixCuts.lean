import QtSelection.Geometry.Polygraph.RankTwoPrefixHorizontalRadical
import QtSelection.Geometry.Polygraph.FixedAssignmentFamilies
import QtSelection.Geometry.Polygraph.SeparatedArrangementRadical

/-!
# The rank-two cut with a freely designated set of earlier added labels
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

variable (K : Type*) [Field K] (κ₀ κ₁ : Type*) [Fintype κ₀]

/-- The added labels from the left summand. Their ordering is immaterial. -/
def prefixFromLeft : Finset (κ₀ ⊕ κ₁) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

local notation "ι" => Fin 2
local notation "A" => CoordinateRing K ι (κ₀ ⊕ κ₁)
local notation "B" => CoordinateRing K ι κ₁
local notation "q" => Ideal.Quotient.mk (relations K ι (κ₀ ⊕ κ₁))
local notation "qB" => Ideal.Quotient.mk (relations K ι κ₁)
local notation "F" => fixAddedLabels K ι κ₀ κ₁ (fun _ ↦ 1)
local notation "J" => fixedAddedLabelIdeal K ι κ₀ κ₁ (fun _ ↦ 1)

private theorem avoids_first_label_iff (f : κ₀ ⊕ κ₁ → Fin 2) :
    (0 : Fin 2) ∉ (prefixFromLeft κ₀ κ₁).image f ↔ ∀ j : κ₀, f (Sum.inl j) = 1 := by
  constructor
  · intro h j
    have hj : Sum.inl j ∈ prefixFromLeft κ₀ κ₁ := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hn : f (Sum.inl j) ≠ 0 := fun he ↦ h (Finset.mem_image.mpr ⟨_, hj, he⟩)
    generalize f (Sum.inl j) = a at hn ⊢
    fin_cases a <;> simp_all
  · intro h hf
    obtain ⟨j, hj, hf⟩ := Finset.mem_image.mp hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact (by decide : (1 : Fin 2) ≠ 0) ((h i).symm.trans hf)

/-- The one-original-label arrangement is the pullback of the first horizontal
coordinate cut along the morphism that fixes the prefix to the other label. -/
theorem splitSingleOriginalIdeal_eq_comap :
    arrangementIdeal K ι (κ₀ ⊕ κ₁) 1 {0} (prefixFromLeft κ₀ κ₁) =
      (Ideal.span ({qB (x K κ₁ 0)} : Set B)).comap (F).toRingHom := by
  ext a
  rw [mem_singleOriginal_arrangement_iff, Ideal.mem_comap, mem_originalHorizontalPrincipal_iff]
  simp only [← ker_eraseHorizontal]
  constructor
  · intro h f
    change eraseHorizontal K ι {0} (restrict K ι κ₁ f (F a)) = 0
    rw [restrict_fixAddedLabels]
    exact h (Sum.elim (fun _ ↦ 1) f) ((avoids_first_label_iff κ₀ κ₁ _).mpr fun _ ↦ rfl)
  · intro h f hf
    let g := f ∘ Sum.inr
    have hg : Sum.elim (fun _ ↦ 1) g = f := by
      funext j
      cases j with
      | inl j => exact ((avoids_first_label_iff κ₀ κ₁ f).mp hf j).symm
      | inr j => rfl
    have hSection := h g
    change eraseHorizontal K ι {0} (restrict K ι κ₁ g (F a)) = 0 at hSection
    rwa [restrict_fixAddedLabels, hg] at hSection

/-- Scheme generators of the same arrangement for an arbitrary split prefix. -/
theorem splitSingleOriginalIdeal_eq_sup :
    arrangementIdeal K ι (κ₀ ⊕ κ₁) 1 {0} (prefixFromLeft κ₀ κ₁) =
      Ideal.span ({q (x K (κ₀ ⊕ κ₁) 0)} : Set A) ⊔ J := by
  have hf : Function.Surjective (F).toRingHom :=
    (fixAddedLabels_leftInverse K ι κ₀ κ₁ (fun _ ↦ 1)).surjective
  have he : (Ideal.span ({q (x K (κ₀ ⊕ κ₁) 0)} : Set A)).map (F).toRingHom =
      Ideal.span ({qB (x K κ₁ 0)} : Set B) := by
    rw [Ideal.map_span, Set.image_singleton]
    simp [fixAddedLabels_mk, fixedAddedSubstitution]
  rw [splitSingleOriginalIdeal_eq_comap, ← he, Ideal.comap_map_of_surjective _ hf,
    ← RingHom.ker_eq_comap_bot, fixAddedLabels_ker]

/-- The horizontal coordinate indexed by the distinguished right-hand label. -/
def splitDistinguishedAdded (κ₀ κ₁ : Type*) : CoordinateRing K (Fin 2) (κ₀ ⊕ (Unit ⊕ κ₁)) :=
  Ideal.Quotient.mk (relations K (Fin 2) (κ₀ ⊕ (Unit ⊕ κ₁))) (a K (Sum.inr (Sum.inl ())))

/-- The cut of the rank-two arrangement by a free added variable, in the form
needed after grouping the sections at a vertical collision. -/
theorem splitSingleOriginal_sup_added_isRadical :
    (arrangementIdeal K (Fin 2) (κ₀ ⊕ (Unit ⊕ κ₁)) 1 {0} (prefixFromLeft κ₀ (Unit ⊕ κ₁)) ⊔
      Ideal.span {splitDistinguishedAdded K κ₀ κ₁}).IsRadical := by
  rw [splitSingleOriginalIdeal_eq_sup, sup_comm (a := Ideal.span _), sup_assoc, ← Ideal.span_union]
  simp only [Set.singleton_union]
  exact fixedPrefixHorizontalIdeal_isRadical K κ₀ κ₁

end QtSelection.Geometry.Polygraph.RankTwo
