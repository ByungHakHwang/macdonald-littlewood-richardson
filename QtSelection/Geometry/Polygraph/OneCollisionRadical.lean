import QtSelection.Geometry.Polygraph.FilteredArrangementRelabel
import QtSelection.Geometry.Polygraph.LocalizedGroupedArrangement
import QtSelection.Geometry.Polygraph.OneActiveArrangementRadical

/-!
# The extra coordinate cut over a vertical configuration with at most one collision
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

variable {α κ : Type*}

/-- Added indices assigned outside the distinguished original cluster. -/
def OutsideAdded (g : κ → α ⊕ Unit) := {j : κ // ∃ a : α, g j = Sum.inl a}

/-- Added indices assigned inside the distinguished original cluster. -/
def InsideAdded (g : κ → α ⊕ Unit) := {j : κ // g j = Sum.inr ()}

/-- Separate the added indices according to their grouped assignments. -/
def splitGroupedAdded (g : κ → α ⊕ Unit) : κ ≃ OutsideAdded g ⊕ InsideAdded g := by
  classical
  let left (j : κ) (hj : g j ≠ Sum.inr ()) : OutsideAdded g := ⟨j, by
    cases he : g j with
    | inl a => exact ⟨a, rfl⟩
    | inr u => cases u; exact (hj he).elim⟩
  refine
    { toFun := fun j ↦ if hj : g j = Sum.inr () then Sum.inr ⟨j, hj⟩ else Sum.inl (left j hj)
      invFun
        | .inl j => j.val
        | .inr j => j.val
      left_inv := ?_
      right_inv := ?_ }
  · intro j
    by_cases hj : g j = Sum.inr () <;> simp [hj, left]
  · rintro (u | u)
    · obtain ⟨a, ha⟩ := u.property
      have hne : g u.val ≠ Sum.inr () := by simp [ha]
      simp [hne, left]
      rfl
    · simp [u.property]
      rfl

/-- The assigned original label in a singleton group outside the distinguished block. -/
def groupedOutsideValue (g : κ → α ⊕ Unit) (j : OutsideAdded g) : α :=
  Classical.choose j.property

private theorem relabel_groupedAssignment (g : κ → α ⊕ Unit) :
    g ∘ (splitGroupedAdded g).symm =
      oneActiveAssignment α (OutsideAdded g) (InsideAdded g) (groupedOutsideValue g) := by
  funext j
  cases j with
  | inl j => exact Classical.choose_spec j.property
  | inr j => exact j.property

theorem addedLabels_form_split {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset (β ⊕ γ)) : oneActiveAddedLabels β γ s.toLeft s.toRight = s := by
  ext j
  cases j <;> simp [oneActiveAddedLabels, Finset.mem_map]

theorem oneActiveFamily_relabel_membership {ι : Type*} (e : ι ≃ α ⊕ Fin 2)
    (g : κ → α ⊕ Unit) (f : κ → ι) :
    (oneActiveGrouping α (Fin 2) ∘ e) ∘ f = g ↔
      e ∘ f ∘ (splitGroupedAdded g).symm ∈
        oneActiveFamily α (Fin 2) (OutsideAdded g) (InsideAdded g) (groupedOutsideValue g) := by
  let d := splitGroupedAdded g
  change (oneActiveGrouping α (Fin 2) ∘ e) ∘ f = g ↔
    oneActiveGrouping α (Fin 2) ∘ e ∘ f ∘ d.symm =
      oneActiveAssignment α (OutsideAdded g) (InsideAdded g) (groupedOutsideValue g)
  have hg : g ∘ d.symm = oneActiveAssignment α (OutsideAdded g) (InsideAdded g) (groupedOutsideValue g) :=
    relabel_groupedAssignment g
  rw [← hg]
  constructor
  · intro hEq
    exact congrArg (fun a : κ → α ⊕ Unit ↦ a ∘ d.symm) hEq
  · intro hEq
    funext k
    have hk := congrFun hEq (d k)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hk

variable (K : Type*) [Field K] (ι κ α : Type*) [DecidableEq ι] [DecidableEq α]
variable (e : ι ≃ α ⊕ Fin 2)

local notation "B" => OrderedRing K ι
local notation "group" => oneActiveGrouping α (Fin 2) ∘ e
local notation "F" g:max => Set.ofPred (fun f : κ → ι ↦ group ∘ f = g)
local notation "J" i:max s:max g:max => filteredArrangementIdeal K ι κ 1
  (Singleton.singleton i : Finset ι) s (F g)
local notation "a" t:max => additionalCoordinate K ι κ (t, false)

private theorem grouped_singleOriginalCut_isRadical (i : ι) (earlier : Finset κ) (t : κ)
    (ht : t ∉ earlier) (g : κ → α ⊕ Unit) :
    (((J i earlier g).map (assignmentFamilyQuotientMap K ι κ (F g)).toRingHom) ⊔
      Ideal.span {assignmentFamilyQuotientMap K ι κ (F g) (a t)}).IsRadical := by
  classical
  apply (filteredArrangement_sup_single_isRadical_iff_quotient K ι κ 1 {i} earlier (F g) (a t)).mp
  let β := OutsideAdded g
  let γ := InsideAdded g
  let d : κ ≃ β ⊕ γ := splitGroupedAdded g
  let h := groupedOutsideValue g
  let s := earlier.map d.toEmbedding
  let oldOutside := s.toLeft
  let oldInside := s.toRight
  let E := polygraphRelabelEquiv K κ e d
  let F' := oneActiveFamily α (Fin 2) β γ h
  let i' := e i
  let t' := d t
  have hT : t' ∉ oneActiveAddedLabels β γ oldOutside oldInside := by
    rw [addedLabels_form_split]
    intro ht'
    have hm : d.symm t' ∈ earlier := Finset.mem_map_equiv.mp ht'
    exact ht (by simpa [t'] using hm)
  have hf (f : κ → ι) : f ∈ F g ↔ e ∘ f ∘ d.symm ∈ F' := oneActiveFamily_relabel_membership e g f
  have hMapBase : (J i earlier g).map E.toRingHom =
      filteredArrangementIdeal K (α ⊕ Fin 2) (β ⊕ γ) 1 {i'}
        (oneActiveAddedLabels β γ oldOutside oldInside) F' := by
    rw [addedLabels_form_split]
    simpa only [Finset.map_singleton, Equiv.toEmbedding_apply, i'] using
      map_filteredArrangementIdeal_polygraphRelabelEquiv K ι κ e d 1 {i} earlier (F g) F' hf
  have hCoord : E (a t) = additionalCoordinate K (α ⊕ Fin 2) (β ⊕ γ) (t', false) := by
    change addedRelabelEquiv K (α ⊕ Fin 2) d
      (originalRelabelEquiv K κ e (additionalCoordinate K ι κ (t, false))) = _
    simp [t']
  let L := filteredArrangementIdeal K (α ⊕ Fin 2) (β ⊕ γ) 1 {i'}
    (oneActiveAddedLabels β γ oldOutside oldInside) F'
  let v := additionalCoordinate K (α ⊕ Fin 2) (β ⊕ γ) (t', false)
  let I := J i earlier g ⊔ Ideal.span {a t}
  have hI : I.map E.toRingHom = L ⊔ Ideal.span {v} := by
    change ((J i earlier g) ⊔ Ideal.span {a t}).map E.toRingHom = _
    rw [Ideal.map_sup, hMapBase, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ L ⊔ Ideal.span {x}) hCoord
  have hRad : (L ⊔ Ideal.span {v}).IsRadical :=
    (filteredArrangement_sup_single_isRadical_iff_quotient K (α ⊕ Fin 2) (β ⊕ γ)
      1 {i'} (oneActiveAddedLabels β γ oldOutside oldInside) F' v).mpr
      (oneActiveArrangement_sup_added_isRadical K α β γ h oldOutside oldInside i' t' hT)
  have hBack := (hI.symm ▸ hRad : (I.map E.toRingHom).IsRadical).comap E.toRingHom
  rw [Ideal.comap_map_of_bijective E.toRingHom E.bijective] at hBack
  exact hBack

variable [Finite ι] [Finite κ] [Finite α]
variable (S : Type*) [CommRing S] [Algebra (OrderedRing K ι) S]
variable (D : Submonoid (OrderedRing K ι)) [hLocalization : IsLocalization D S]

include D hLocalization in
/-- Haiman's extra horizontal cut is reduced over any vertical localization
separating all original labels except possibly a designated pair. -/
theorem oneCollision_singleOriginal_sup_added_isRadical
    (hSeparated : ∀ ⦃i j : ι⦄, group i ≠ group j → IsUnit (algebraMap B S (X (i, true) - X (j, true))))
    (i : ι) (earlier : Finset κ) (t : κ) (ht : t ∉ earlier) :
    (((arrangementIdeal K ι κ 1 {i} earlier) ⊔ Ideal.span {a t}).map (familyTensorInclude K ι κ S)).IsRadical :=
  localized_arrangementIdeal_sup_single_isRadical_of_grouped K ι κ S D group hSeparated 1 {i} earlier (a t)
    (fun g ↦ grouped_singleOriginalCut_isRadical K ι κ α e i earlier t ht g)

section AtPrime

variable {ι κ : Type*} [DecidableEq ι]

/-- Split two distinct original labels from the remaining original labels. -/
def splitOriginalPair (l r : ι) (hlr : l ≠ r) : ι ≃ {j // j ≠ l ∧ j ≠ r} ⊕ Fin 2 where
  toFun j := if hl : j = l then .inr 0 else
    if hr : j = r then .inr 1 else .inl ⟨j, hl, hr⟩
  invFun
    | .inl j => j.val
    | .inr j => if j = 0 then l else r
  left_inv j := by
    by_cases hl : j = l
    · simp [hl]
    · by_cases hr : j = r <;> simp [hl, hr, Ne.symm hlr]
  right_inv j := by
    rcases j with j | j
    · simp [j.property.1, j.property.2]
    · fin_cases j <;> simp [Ne.symm hlr]

@[simp]
theorem splitOriginalPair_left (l r : ι) (hlr : l ≠ r) : splitOriginalPair l r hlr l = Sum.inr 0 := by
  simp [splitOriginalPair]

@[simp]
theorem splitOriginalPair_right (l r : ι) (hlr : l ≠ r) : splitOriginalPair l r hlr r = Sum.inr 1 := by
  simp [splitOriginalPair, hlr.symm]

theorem splitOriginalPair_verticalGroupsSeparated_atPrime (l r : ι) (hlr : l ≠ r)
    (p : Ideal (OrderedRing K ι)) [p.IsPrime]
    (hp : ∀ ⦃i j : ι⦄, i ≠ j → ¬ ((i = l ∧ j = r) ∨ (i = r ∧ j = l)) →
      (X (i, true) - X (j, true)) ∉ p) :
    ∀ ⦃u v : ι⦄,
      (oneActiveGrouping {j : ι // j ≠ l ∧ j ≠ r} (Fin 2) ∘ splitOriginalPair l r hlr) u ≠
        (oneActiveGrouping {j : ι // j ≠ l ∧ j ≠ r} (Fin 2) ∘ splitOriginalPair l r hlr) v →
      IsUnit (algebraMap (OrderedRing K ι) (Localization.AtPrime p) (X (u, true) - X (v, true))) := by
  let α := {j : ι // j ≠ l ∧ j ≠ r}
  let e := splitOriginalPair l r hlr
  intro u v hGroup
  have hu : u ≠ v := fun h ↦ hGroup (congrArg (oneActiveGrouping α (Fin 2) ∘ e) h)
  have hPair : (oneActiveGrouping α (Fin 2) ∘ e) l = (oneActiveGrouping α (Fin 2) ∘ e) r := by
    change oneActiveGrouping α (Fin 2) (splitOriginalPair l r hlr l) =
      oneActiveGrouping α (Fin 2) (splitOriginalPair l r hlr r)
    rw [splitOriginalPair_left, splitOriginalPair_right]
    rfl
  have hOther : ¬ ((u = l ∧ v = r) ∨ (u = r ∧ v = l)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hGroup hPair
    · exact hGroup hPair.symm
  exact IsLocalization.map_units (Localization.AtPrime p) (⟨_, hp hu hOther⟩ : p.primeCompl)

variable [Finite ι] [Finite κ]

end AtPrime

end QtSelection.Geometry.Polygraph
