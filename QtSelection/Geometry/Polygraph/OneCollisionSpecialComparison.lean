import QtSelection.Geometry.Polygraph.OneCollisionRadical
import QtSelection.Geometry.Polygraph.OneActiveSpecialComparison
import QtSelection.Geometry.Polygraph.LocalizedFamilyCuts

/-!
# Haiman's special-arrangement intersection over one vertical collision
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ α : Type*) [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable (e : ι ≃ α ⊕ Fin 2)

local notation "A" => CoordinateRing K ι κ
local notation "B" => OrderedRing K ι
local notation "group" => oneActiveGrouping α (Fin 2) ∘ e
local notation "F" g:max => Set.ofPred (fun f : κ → ι ↦ group ∘ f = g)
local notation "z" allowed:max earlier:max t:max g:max =>
  assignmentFamilyCutIdeal K ι κ (freshAssignmentFamily ι κ allowed earlier t ∩ F g) (Sum.inr t)

private theorem groupedSpecialComparison (i : ι) (earlier : Finset κ) (t : κ) (ht : t ∉ earlier)
    (g : κ → α ⊕ Unit) :
    z (fun u ↦ u = i) earlier t g ⊔ z (fun u ↦ u ≠ i) earlier t g =
      z (fun u ↦ u = i) earlier t g ⊔ filteredArrangementIdeal K ι κ 1 {i} (insert t earlier) (F g) := by
  classical
  let β := OutsideAdded g
  let γ := InsideAdded g
  let d := splitGroupedAdded g
  let h := groupedOutsideValue g
  let F' := oneActiveFamily α (Fin 2) β γ h
  let s := earlier.map d.toEmbedding
  let oldOutside := s.toLeft
  let oldInside := s.toRight
  let newOld := oneActiveAddedLabels β γ oldOutside oldInside
  let i' := e i
  let t' := d t
  let E := polygraphRelabelEquiv K κ e d
  have hOld : earlier.map d.toEmbedding = newOld := (addedLabels_form_split s).symm
  have ht' : t' ∉ newOld := by
    rw [← hOld]
    intro hmem
    have hm : d.symm t' ∈ earlier := Finset.mem_map_equiv.mp hmem
    exact ht (by simpa [t'] using hm)
  have hFam (f : κ → ι) : f ∈ F g ↔ e ∘ f ∘ d.symm ∈ F' :=
    oneActiveFamily_relabel_membership e g f
  have hMap (allowed : ι → Prop) (allowed' : α ⊕ Fin 2 → Prop)
      (hAllow : ∀ u, allowed u ↔ allowed' (e u)) :
      (z allowed earlier t g).map E.toRingHom =
        assignmentFamilyCutIdeal K (α ⊕ Fin 2) (β ⊕ γ)
          (freshAssignmentFamily (α ⊕ Fin 2) (β ⊕ γ) allowed' newOld t' ∩ F') (.inr t') := by
    have hf (f : κ → ι) : f ∈ freshAssignmentFamily ι κ allowed earlier t ∩ F g ↔
        e ∘ f ∘ d.symm ∈ freshAssignmentFamily (α ⊕ Fin 2) (β ⊕ γ) allowed'
          (earlier.map d.toEmbedding) (d t) ∩ F' :=
      (mem_freshAssignmentFamily_relabel_iff ι κ e d allowed allowed' hAllow earlier t f).and (hFam f)
    have hm := map_assignmentFamilyCutIdeal_polygraphRelabelEquiv K e d _ _ hf (.inr t)
    rw [hOld] at hm
    exact hm
  have hEq (u : ι) : u = i ↔ e u = i' := e.injective.eq_iff.symm
  have hY := map_filteredArrangementIdeal_polygraphRelabelEquiv K ι κ e d 1 {i} (insert t earlier) (F g) F' hFam
  have hY' : (filteredArrangementIdeal K ι κ 1 {i} (insert t earlier) (F g)).map E.toRingHom =
      filteredArrangementIdeal K (α ⊕ Fin 2) (β ⊕ γ) 1 {i'} (insert t' newOld) F' := by
    simpa only [Finset.map_singleton, Equiv.toEmbedding_apply, Finset.map_insert, hOld, i', t'] using hY
  apply (E.toRingEquiv.idealComapOrderIso.symm).injective
  have hIdealMap (I : Ideal A) : E.toRingEquiv.idealComapOrderIso.symm I = I.map E.toRingHom := rfl
  rw [hIdealMap, hIdealMap, Ideal.map_sup, Ideal.map_sup,
    hMap (fun u ↦ u = i) (fun u ↦ u = i') hEq,
    hMap (fun u ↦ u ≠ i) (fun u ↦ u ≠ i') (fun u ↦ (hEq u).not), hY']
  exact oneActiveSpecialComparison_all K α β γ h oldOutside oldInside i' t' ht'

set_option quotPrecheck false
set_option hygiene false
local notation "U" => S ⊗[B] A
local notation "u" => familyTensorInclude K ι κ S
local notation "J" => groupedAssignmentIdeal K ι κ S group
local notation "freshCut" allowed:max earlier:max t:max =>
  assignmentFamilyCutIdeal K ι κ (freshAssignmentFamily ι κ allowed earlier t) (Sum.inr t)
set_option hygiene true

variable [Finite ι] [Finite κ] [Finite α]
variable (S : Type*) [CommRing S] [Algebra (OrderedRing K ι) S]
variable (D : Submonoid (OrderedRing K ι)) [hLocalization : IsLocalization D S]

local instance specialComparisonTensorCommRing : CommRing U := Algebra.TensorProduct.instCommRing

include D hLocalization in
/-- The scheme-theoretic equality of (141) after localizing the ordered
coordinates so that all groups but the selected two-label group separate. -/
theorem oneCollisionSpecialComparison
    (hSeparated : ∀ ⦃i j : ι⦄, group i ≠ group j → IsUnit (algebraMap B S (X (i, true) - X (j, true))))
    (i : ι) (earlier : Finset κ) (t : κ) (ht : t ∉ earlier) :
    ((freshCut (fun j ↦ j = i) earlier t) ⊔ (freshCut (fun j ↦ j ≠ i) earlier t)).map u =
      ((freshCut (fun j ↦ j = i) earlier t) ⊔ arrangementIdeal K ι κ 1 {i} (insert t earlier)).map u := by
  let : Module.Flat B S := IsLocalization.flat S D
  apply ideal_eq_of_map_groupedAssignmentQuotients K ι κ S group hSeparated
  intro g
  let E := groupedAssignmentQuotientEquiv K ι κ S D group g
  let p := Ideal.Quotient.mk (J g)
  let q := (assignmentFamilyQuotientMap K ι κ (F g)).toRingHom
  let v := includeGroupedFamily K ι κ S group g
  apply (E.toRingEquiv.idealComapOrderIso.symm).injective
  have hIdealMap (L : Ideal (U ⧸ J g)) : E.toRingEquiv.idealComapOrderIso.symm L = L.map E.toRingHom := rfl
  rw [hIdealMap, hIdealMap]
  simp only [Ideal.map_sup]
  have hLeft (allowed : ι → Prop) :
      (((freshCut allowed earlier t).map u).map p).map E.toRingHom =
        ((z allowed earlier t g).map q).map v :=
    map_assignmentFamilyCutIdeal_groupedFamily K ι κ S D group hSeparated _ g (Sum.inr t)
  have hRight :
      (((arrangementIdeal K ι κ 1 {i} (insert t earlier)).map u).map p).map E.toRingHom =
        ((filteredArrangementIdeal K ι κ 1 {i} (insert t earlier) (F g)).map q).map v :=
    map_arrangementIdeal_groupedFamily_eq_filtered K ι κ S D group hSeparated 1 {i} (insert t earlier) g
  rw [hLeft, hLeft, hRight]
  simpa only [Ideal.map_sup] using
    congrArg (fun L : Ideal A ↦ (L.map q).map v)
      (groupedSpecialComparison K ι κ α e i earlier t ht g)

/-- Haiman's equation (141) at a prime with at most one pair of colliding vertical coordinates. -/
theorem oneCollisionSpecialComparison_atPrime (l r : ι) (hlr : l ≠ r)
    (p : Ideal (OrderedRing K ι)) [p.IsPrime]
    (hp : ∀ ⦃i j : ι⦄, i ≠ j → ¬ ((i = l ∧ j = r) ∨ (i = r ∧ j = l)) →
      (X (i, true) - X (j, true)) ∉ p)
    (i : ι) (earlier : Finset κ) (t : κ) (ht : t ∉ earlier) :
    ((freshCut (fun j ↦ j = i) earlier t) ⊔ (freshCut (fun j ↦ j ≠ i) earlier t)).map
      (familyTensorInclude K ι κ (Localization.AtPrime p)) =
    ((freshCut (fun j ↦ j = i) earlier t) ⊔ arrangementIdeal K ι κ 1 {i} (insert t earlier)).map
      (familyTensorInclude K ι κ (Localization.AtPrime p)) :=
  oneCollisionSpecialComparison K ι κ _ (splitOriginalPair l r hlr) (Localization.AtPrime p) p.primeCompl
    (splitOriginalPair_verticalGroupsSeparated_atPrime K l r hlr p hp) i earlier t ht

end QtSelection.Geometry.Polygraph
