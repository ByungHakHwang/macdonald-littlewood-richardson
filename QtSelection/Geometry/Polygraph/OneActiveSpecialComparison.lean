import QtSelection.Geometry.Polygraph.OneActiveArrangement
import QtSelection.Geometry.Polygraph.RotatedSpecialRankTwo

/-!
# The special cross-intersection in a component with two active original labels
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (α β κ : Type*)
variable [DecidableEq α] [DecidableEq β] [DecidableEq κ]
variable (h : β → α) (oldOutside : Finset β) (oldInside : Finset κ)

local notation "ι" => Fin 2
local notation "F" => oneActiveFamily α ι β κ h
local notation "T" => oneActiveAddedLabels β κ oldOutside oldInside
local notation "G" => AssignmentFamilyCoordinateRing K (α ⊕ ι) (β ⊕ κ) F
local notation "W" => CoordinateRing K ι κ
local notation "P" => MvPolynomial (α × Bool) W
local notation "q" => assignmentFamilyQuotientMap K (α ⊕ ι) (β ⊕ κ) F
local notation "e" => oneActivePolynomialEquiv K α ι β κ h

private theorem outerFresh_eq_image (allowed : ι → Prop) (allowed' : α ⊕ ι → Prop)
    (hAllowed : ∀ i : ι, allowed i ↔ allowed' (.inr i)) (t : κ) :
    freshAssignmentFamily (α ⊕ ι) (β ⊕ κ) allowed' T (.inr t) ∩ F =
      (oneActiveExtendAssignment α ι β κ h) ''
        freshAssignmentFamily ι κ allowed oldInside t := by
  ext f
  constructor
  · rintro ⟨hf, hf'⟩
    obtain ⟨g, rfl⟩ := exists_oneActiveExtendAssignment_eq α ι β κ h f hf'
    have ha : allowed' (Sum.inr (g t)) := hf.1
    have hb : Sum.inr (g t) ∉ (T).image (oneActiveExtendAssignment α ι β κ h g) := hf.2
    refine ⟨g, ⟨(hAllowed (g t)).mpr ha, ?_⟩, rfl⟩
    exact (oneActiveAddedLabels_mem_image_inside α ι β κ h oldOutside oldInside g (g t)).not.mp hb
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨(hAllowed (g t)).mp hg.1, ?_⟩, oneActiveExtendAssignment_mem α ι β κ h g⟩
    exact (oneActiveAddedLabels_mem_image_inside α ι β κ h oldOutside oldInside g (g t)).not.mpr hg.2

/-- Restriction of a fresh-label cut in an active component is the extension
of that special arrangement in the active cluster. -/
theorem oneActiveFreshCut_map (allowed : ι → Prop) (allowed' : α ⊕ ι → Prop)
    (hAllowed : ∀ i : ι, allowed i ↔ allowed' (.inr i)) (t : κ) :
    (((assignmentFamilyCutIdeal K (α ⊕ ι) (β ⊕ κ)
      (freshAssignmentFamily (α ⊕ ι) (β ⊕ κ) allowed' T (.inr t) ∩ F) (.inr (.inr t))).map
      (q).toRingHom).map (e).toRingHom) =
    (assignmentFamilyCutIdeal K ι κ (freshAssignmentFamily ι κ allowed oldInside t) (.inr t)).map
      (C : W →+* P) := by
  rw [outerFresh_eq_image α β κ h oldOutside oldInside allowed allowed' hAllowed t]
  simp only [assignmentFamilyCutIdeal, Ideal.map_sup]
  rw [oneActiveAssignmentFamilyIdeal_map K α ι β κ h]
  simp only [Ideal.map_span, Set.image_singleton]
  congr 2
  apply congrArg (fun x : P ↦ ({x} : Set P))
  change (e) (q (Ideal.Quotient.mk (relations K (α ⊕ ι) (β ⊕ κ)) (X (.inr (.inr t, false))))) =
    C (Ideal.Quotient.mk (relations K ι κ) (X (.inr (t, false))))
  rw [assignmentFamilyQuotientMap_mk, oneActivePolynomialEquiv_X_active]

private theorem insert_activeAddedLabels (t : κ) :
    insert (Sum.inr t) T = oneActiveAddedLabels β κ oldOutside (insert t oldInside) := by
  ext j
  cases j <;> simp [oneActiveAddedLabels, Finset.mem_map, Finset.mem_insert]

/-- The scheme intersection in Haiman's equation (141) on an actual component where the original
label being cut and the distinguished addition both belong to the active cluster. -/
theorem oneActiveSpecialComparison (i : ι) (t : κ) (ht : t ∉ oldInside) :
    (assignmentFamilyCutIdeal K (α ⊕ ι) (β ⊕ κ)
        (freshAssignmentFamily (α ⊕ ι) (β ⊕ κ) (fun u ↦ u = Sum.inr i) T (.inr t) ∩ F)
        (.inr (.inr t))).map (q).toRingHom ⊔
      (assignmentFamilyCutIdeal K (α ⊕ ι) (β ⊕ κ)
        (freshAssignmentFamily (α ⊕ ι) (β ⊕ κ) (fun u ↦ u ≠ Sum.inr i) T (.inr t) ∩ F)
        (.inr (.inr t))).map (q).toRingHom =
    (assignmentFamilyCutIdeal K (α ⊕ ι) (β ⊕ κ)
        (freshAssignmentFamily (α ⊕ ι) (β ⊕ κ) (fun u ↦ u = Sum.inr i) T (.inr t) ∩ F)
        (.inr (.inr t))).map (q).toRingHom ⊔
      (filteredArrangementIdeal K (α ⊕ ι) (β ⊕ κ) 1 {Sum.inr i} (insert (Sum.inr t) T) F).map
        (q).toRingHom := by
  apply (e).toRingEquiv.idealComapOrderIso.symm.injective
  have hIdealMap (I : Ideal G) : (e).toRingEquiv.idealComapOrderIso.symm I = I.map (e).toRingHom := rfl
  rw [hIdealMap, hIdealMap, Ideal.map_sup, Ideal.map_sup]
  have hEq (u : ι) : u = i ↔ (Sum.inr u : α ⊕ ι) = Sum.inr i :=
    Sum.inr_injective.eq_iff.symm
  rw [oneActiveFreshCut_map K α β κ h oldOutside oldInside (fun u ↦ u = i) _ hEq t,
      oneActiveFreshCut_map K α β κ h oldOutside oldInside (fun u ↦ u ≠ i) _ (fun u ↦ (hEq u).not) t,
      insert_activeAddedLabels, oneActiveFilteredArrangement_map_inside, ← Ideal.map_sup,
      ← Ideal.map_sup, RankTwo.rotatedSpecialComparison_rankTwo K i oldInside t ht]

section AnyGroupPosition

local notation "Z₀" i:max t:max => assignmentFamilyCutIdeal K (α ⊕ ι) (β ⊕ κ)
  (freshAssignmentFamily (α ⊕ ι) (β ⊕ κ) (fun u ↦ u = i) T t ∩ F) (Sum.inr t)
local notation "Z₁" i:max t:max => assignmentFamilyCutIdeal K (α ⊕ ι) (β ⊕ κ)
  (freshAssignmentFamily (α ⊕ ι) (β ⊕ κ) (fun u ↦ u ≠ i) T t ∩ F) (Sum.inr t)
local notation "Y" i:max t:max => filteredArrangementIdeal K (α ⊕ ι) (β ⊕ κ) 1
  (Singleton.singleton i : Finset (α ⊕ ι)) (insert t T) F

private theorem emptyFreshCut_eq_top (allowed : (α ⊕ ι) → Prop) (t : β ⊕ κ)
    (hNone : ∀ f ∈ F, ¬ allowed (f t)) :
    assignmentFamilyCutIdeal K (α ⊕ ι) (β ⊕ κ)
      (freshAssignmentFamily (α ⊕ ι) (β ⊕ κ) allowed T t ∩ F) (.inr t) = ⊤ := by
  apply top_unique
  intro a _
  apply (mem_assignmentFamilyCutIdeal_iff K (α ⊕ ι) (β ⊕ κ) _ _ a).mpr
  intro f
  exact (hNone f.val f.property.2 f.property.1.1).elim

private theorem emptyFilteredCut_eq_top (i : α ⊕ ι) (t : β ⊕ κ) (hAll : ∀ f ∈ F, f t = i) :
    Y i t = ⊤ := by
  apply top_unique
  intro a _
  apply Ideal.mem_iInf.mpr
  intro c
  have hT : c.val.val.2 = {i} :=
    Finset.eq_of_subset_of_card_le c.val.property.1 (by simpa using c.val.property.2.2)
  have hf : c.val.val.1 t = i := hAll c.val.val.1 c.property
  have hContra : i ∈ (insert t T).image c.val.val.1 :=
    Finset.mem_image.mpr ⟨t, Finset.mem_insert_self _ _, hf⟩
  exact (Finset.disjoint_left.mp c.val.property.2.1 (hT.symm ▸ Finset.mem_singleton_self _) hContra).elim

private theorem familyIdeal_le_oneActiveFresh (allowed : (α ⊕ ι) → Prop) (t : β ⊕ κ) :
    assignmentFamilyIdeal K (α ⊕ ι) (β ⊕ κ) F ≤
      assignmentFamilyCutIdeal K (α ⊕ ι) (β ⊕ κ)
        (freshAssignmentFamily (α ⊕ ι) (β ⊕ κ) allowed T t ∩ F) (.inr t) := by
  intro a ha
  apply (mem_assignmentFamilyCutIdeal_iff K (α ⊕ ι) (β ⊕ κ) _ _ a).mpr
  intro f
  have hf : restrict K (α ⊕ ι) (β ⊕ κ) f.val a = 0 := Ideal.mem_iInf.mp ha ⟨f.val, f.property.2⟩
  rw [hf, map_zero]

/-- The same comparison on any component of the split two-point model,
including the cases where one or both sides are empty. -/
theorem oneActiveSpecialComparison_all (i : α ⊕ ι) (t : β ⊕ κ) (ht : t ∉ T) :
    Z₀ i t ⊔ Z₁ i t = Z₀ i t ⊔ Y i t := by
  rcases t with j | t
  · have hAll (f) (hf : f ∈ F) : f (Sum.inl j) = Sum.inl (h j) := by
      obtain ⟨g, rfl⟩ := exists_oneActiveExtendAssignment_eq α ι β κ h f hf
      rfl
    by_cases hi : Sum.inl (h j) = i
    · have hh (f) (hf : f ∈ F) : f (Sum.inl j) = i := (hAll f hf).trans hi
      rw [emptyFreshCut_eq_top K α β κ h oldOutside oldInside (fun u ↦ u ≠ i) (Sum.inl j)
        (fun f hf hne ↦ hne (hh f hf)), emptyFilteredCut_eq_top K α β κ h oldOutside oldInside i (Sum.inl j) hh]
    · rw [emptyFreshCut_eq_top K α β κ h oldOutside oldInside (fun u ↦ u = i) (Sum.inl j)
        (fun f hf he ↦ hi ((hAll f hf).symm.trans he)), top_sup_eq, top_sup_eq]
  · rcases i with j | i
    · have hh (f) (hf : f ∈ F) : f (Sum.inr t) ≠ Sum.inl j := by
        obtain ⟨g, rfl⟩ := exists_oneActiveExtendAssignment_eq α ι β κ h f hf
        exact Sum.inr_ne_inl
      rw [emptyFreshCut_eq_top K α β κ h oldOutside oldInside (fun u ↦ u = Sum.inl j) (Sum.inr t) hh,
        top_sup_eq, top_sup_eq]
    · have ht' : t ∉ oldInside := fun hmem ↦ ht
        (Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨t, hmem, rfl⟩)))
      let q₀ := (q).toRingHom
      have hs : Function.Surjective q₀ := assignmentFamilyQuotientMap_surjective K (α ⊕ ι) (β ⊕ κ) F
      have hKer : RingHom.ker q₀ ≤ Z₀ (Sum.inr i) (Sum.inr t) := by
        rw [show RingHom.ker q₀ = assignmentFamilyIdeal K (α ⊕ ι) (β ⊕ κ) F from
          assignmentFamilyQuotientMap_ker K (α ⊕ ι) (β ⊕ κ) F]
        exact familyIdeal_le_oneActiveFresh K α β κ h oldOutside oldInside _ _
      have hm := oneActiveSpecialComparison K α β κ h oldOutside oldInside i t ht'
      have he : ((Z₀ (Sum.inr i) (Sum.inr t)) ⊔ Z₁ (Sum.inr i) (Sum.inr t)).map q₀ =
          ((Z₀ (Sum.inr i) (Sum.inr t)) ⊔ Y (Sum.inr i) (Sum.inr t)).map q₀ := by
        rw [Ideal.map_sup, Ideal.map_sup]
        exact hm
      have hc := congrArg (Ideal.comap q₀) he
      simp only [Ideal.comap_map_of_surjective q₀ hs, ← RingHom.ker_eq_comap_bot,
        sup_eq_left.mpr (hKer.trans le_sup_left)] at hc
      exact hc

end AnyGroupPosition

end QtSelection.Geometry.Polygraph
