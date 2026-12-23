import QtSelection.Geometry.Polygraph.ArrangementSumSaturation
import QtSelection.Geometry.Polygraph.RankTwoCommonBasisDegrees
import QtSelection.Geometry.Polygraph.OriginalTypeRelabel

/-!
# Radicality for sums of rank-two prefix arrangements
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo

/-- A downward-closed subset of a finite ordinal is the prefix of its cardinality. -/
theorem eq_labelPrefix_card_of_isLowerSet {l : ℕ} (s : Finset (Fin l))
    (hs : IsLowerSet (s : Set (Fin l))) : s = labelPrefix l s.card := by
  by_cases he : s = ∅
  · subst s
    simp [labelPrefix]
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  let last := s.max' hne
  have hLast : last ∈ s := Finset.max'_mem s hne
  have hSet : s = labelPrefix l (last.val + 1) := by
    ext i
    rw [mem_labelPrefix]
    exact ⟨fun hi ↦ Nat.lt_succ_of_le (Finset.le_max' s i hi), fun hi ↦
      hs (Nat.le_of_lt_succ hi : i ≤ last) hLast⟩
  have hCard : s.card = last.val + 1 := by
    rw [hSet, labelPrefix, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.succ_le_of_lt last.isLt)]
  rw [hCard]
  exact hSet

/-- Relabelling a lower set by the increasing enumeration gives a prefix. -/
theorem map_labelPrefix_of_orderIso {κ : Type*} [LinearOrder κ] {l : ℕ}
    (e : κ ≃o Fin l) (s : Finset κ) (hs : IsLowerSet (s : Set κ)) :
    s.map e.toEquiv.toEmbedding = labelPrefix l s.card := by
  rw [← Finset.card_map (f := e.toEquiv.toEmbedding) (s := s)]
  apply eq_labelPrefix_card_of_isLowerSet
  intro a b hba ha
  obtain ⟨x, hx, he⟩ := Finset.mem_map.mp ha
  have hle : e.symm b ≤ x := by
    apply e.le_iff_le.mp
    simp only [e.apply_symm_apply]
    exact hba.trans_eq he.symm
  exact Finset.mem_map.mpr ⟨e.symm b, hs hle hx, e.apply_symm_apply b⟩

namespace RankTwo

variable (K : Type*) [Field K]

/-- The sum of two prefix arrangement ideals in rank two is radical. -/
theorem prefixArrangementIdeal_sup_isRadical (l m₁ r₁ k₁ m₂ r₂ k₂ : ℕ) :
    (prefixArrangementIdeal K 2 l m₁ r₁ k₁ ⊔ prefixArrangementIdeal K 2 l m₂ r₂ k₂).IsRadical := by
  apply arrangementIdeal_sup_isRadical_of_saturated
  let V := VerticalRing K (Fin 2)
  let I := prefixArrangementIdeal K 2 l m₁ r₁ k₁
  let J := prefixArrangementIdeal K 2 l m₂ r₂ k₂
  let b := canonicalBasis K l
  let s := arrangementSelected l m₁ r₁ k₁
  let t := arrangementSelected l m₂ r₂ k₂
  have he : (I ⊔ J).restrictScalars V = basisSubsetSpan b (s ∪ t) := by
    change (I ⊔ J : Submodule _ _).restrictScalars V = _
    rw [Submodule.restrictScalars_sup, basisSubsetSpan_union]
    exact congrArg₂ (· ⊔ ·) (arrangementIdeal_eq_span_canonicalBasis K m₁ r₁ k₁)
      (arrangementIdeal_eq_span_canonicalBasis K m₂ r₂ k₂)
  intro d x hd hx
  change x ∈ (I ⊔ J).restrictScalars V
  change d • x ∈ (I ⊔ J).restrictScalars V at hx
  rw [he] at hx ⊢
  exact mem_basisSubsetSpan_of_smul_mem b (s ∪ t) hd hx

end RankTwo

end QtSelection.Geometry.Polygraph
