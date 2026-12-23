import QtSelection.Geometry.Polygraph.OneActiveArrangement
import QtSelection.Geometry.Polygraph.RankTwoArbitraryPrefixCuts

/-!
# The extra horizontal cut in a component with a two-point active block
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (α β κ : Type*)
variable [DecidableEq α] [DecidableEq β] [DecidableEq κ]
variable (h : β → α) (oldOutside : Finset β) (oldInside : Finset κ)

local notation "ι" => Fin 2
local notation "V" => CoordinateRing K ι κ
local notation "P" => MvPolynomial (α × Bool) V
local notation "F" => oneActiveFamily α ι β κ h
local notation "e" => oneActivePolynomialEquiv K α ι β κ h
local notation "q" => assignmentFamilyQuotientMap K (α ⊕ ι) (β ⊕ κ) F
local notation "old" => oneActiveAddedLabels β κ oldOutside oldInside
local notation "L" i:max => filteredArrangementIdeal K (α ⊕ ι) (β ⊕ κ) 1
  (Singleton.singleton i : Finset (α ⊕ ι)) old F
local notation "a" j:max => additionalCoordinate K (α ⊕ ι) (β ⊕ κ) (j, false)
local notation "v" j:max => additionalCoordinate K ι κ (j, false)

omit [DecidableEq α] [DecidableEq β] [DecidableEq κ] in
private theorem map_added_outside (j : β) : (e) (q (a (Sum.inl j))) = X (h j, false) := by
  simp [additionalCoordinate]

omit [DecidableEq α] [DecidableEq β] [DecidableEq κ] in
private theorem map_added_inside (j : κ) : (e) (q (a (Sum.inr j))) = C (v j) := by
  simp [additionalCoordinate]

omit [DecidableEq α] [DecidableEq β] [DecidableEq κ] in
private theorem twoOutsideCuts_radical (i j : α) :
    (Ideal.span ({X (i, false)} : Set P) ⊔ Ideal.span ({X (j, false)} : Set P)).IsRadical := by
  rw [← Ideal.span_union, Set.singleton_union]
  simpa only [polynomialVariableIdeal, Set.image_insert_eq, Set.image_singleton,
    Ideal.map_bot, sup_bot_eq] using
    polynomialVariableIdeal_sup_coeff_isRadical V (α × Bool) ({(i, false), (j, false)} : Set (α × Bool))
      (⊥ : Ideal V) Ideal.isRadical_bot

omit [DecidableEq α] [DecidableEq β] [DecidableEq κ] in
private theorem outsideCut_sup_coefficient_radical (i : α) (J : Ideal V) (hJ : J.IsRadical) :
    (Ideal.span ({X (i, false)} : Set P) ⊔ J.map (C : V →+* P)).IsRadical := by
  simpa only [polynomialVariableIdeal, Set.image_singleton] using
    polynomialVariableIdeal_sup_coeff_isRadical V (α × Bool) ({(i, false)} : Set (α × Bool)) J hJ

omit [DecidableEq α] [DecidableEq β] [DecidableEq κ] in
private theorem coefficientCut_radical (J : Ideal V) (hJ : J.IsRadical) :
    (J.map (C : V →+* P)).IsRadical := by
  simpa only [polynomialVariableIdeal, Set.image_empty, Ideal.span_empty, bot_sup_eq] using
    polynomialVariableIdeal_sup_coeff_isRadical V (α × Bool) ∅ J hJ

/-- The actual unlocalized grouped component cut by the one-original arrangement
and a later added coordinate is reduced when its active cluster has two labels. -/
theorem oneActiveArrangement_sup_added_isRadical (i : α ⊕ Fin 2) (t : β ⊕ κ) (ht : t ∉ old) :
    (((L i).map (q).toRingHom) ⊔ Ideal.span {q (a t)}).IsRadical := by
  let J := (((L i).map (q).toRingHom) ⊔ Ideal.span {q (a t)})
  suffices hRad : (J.map (e).toRingHom).IsRadical by
    have hBack := hRad.comap (e).toRingHom
    rw [Ideal.comap_map_of_bijective (e).toRingHom (e).bijective] at hBack
    exact hBack
  change ((((L i).map (q).toRingHom) ⊔ Ideal.span {q (a t)}).map (e).toRingHom).IsRadical
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  rcases i with i | i
  · rw [oneActiveFilteredArrangement_map_outside]
    by_cases hi : i ∈ oldOutside.image h
    · rw [ite_eq_left hi, top_sup_eq]
      exact fun _ _ ↦ Submodule.mem_top
    · rw [ite_eq_right hi]
      rcases t with j | j
      · rw [show (e).toRingHom (q (a (Sum.inl j))) = _ from map_added_outside K α β κ h j]
        exact twoOutsideCuts_radical K α κ i (h j)
      · rw [show (e).toRingHom (q (a (Sum.inr j))) = _ from map_added_inside K α β κ h j]
        have hp : (Ideal.span {v j}).IsRadical :=
          coordinateRingHorizontalPrincipal_isRadical K ι κ (Sum.inr j)
        have hh := outsideCut_sup_coefficient_radical K α κ i (Ideal.span {v j}) hp
        rwa [Ideal.map_span, Set.image_singleton] at hh
  · rw [oneActiveFilteredArrangement_map_inside]
    rcases t with j | j
    · rw [show (e).toRingHom (q (a (Sum.inl j))) = _ from map_added_outside K α β κ h j, sup_comm]
      exact outsideCut_sup_coefficient_radical K α κ (h j) _ (arrangementIdeal_isRadical K ι κ 1 {i} oldInside)
    · rw [show (e).toRingHom (q (a (Sum.inr j))) = _ from map_added_inside K α β κ h j]
      have hJ : j ∉ oldInside := fun hj ↦ ht
        (Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨j, hj, rfl⟩)))
      have hRad := RankTwo.singleOriginal_sup_added_isRadical K i oldInside j hJ
      have hh := coefficientCut_radical K α κ _ hRad
      rwa [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at hh

end QtSelection.Geometry.Polygraph
