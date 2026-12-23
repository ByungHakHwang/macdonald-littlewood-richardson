import QtSelection.Geometry.Polygraph.FamilyCutRelabel
import QtSelection.Geometry.Polygraph.RankTwoArbitraryPrefixCuts

/-!
# The rank-two special-arrangement comparison with arbitrary label sets
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

section FreshAssignments

variable (ι κ : Type*) [DecidableEq ι]

/-- The distinguished added label receives an allowed original label which
does not occur among the designated earlier assignments. -/
def freshAssignmentFamily (allowed : ι → Prop) (earlier : Finset κ) (t : κ) : Set (κ → ι) :=
  {f | allowed (f t) ∧ f t ∉ earlier.image f}

variable {ι' κ' : Type*} [DecidableEq ι']

theorem mem_freshAssignmentFamily_relabel_iff (e : ι ≃ ι') (d : κ ≃ κ')
    (allowed : ι → Prop) (allowed' : ι' → Prop) (h : ∀ i, allowed i ↔ allowed' (e i))
    (earlier : Finset κ) (t : κ) (f : κ → ι) :
    f ∈ freshAssignmentFamily ι κ allowed earlier t ↔
      e ∘ f ∘ d.symm ∈ freshAssignmentFamily ι' κ' allowed' (earlier.map d.toEmbedding) (d t) := by
  have ht : (e ∘ f ∘ d.symm) (d t) = e (f t) := by simp
  have he : e (f t) ∈ (earlier.map d.toEmbedding).image (e ∘ f ∘ d.symm) ↔
      f t ∈ earlier.image f := by
    constructor
    · intro ha
      obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      have hEq' : e (f k) = e (f t) := by simpa only [Equiv.toEmbedding_apply, Function.comp_apply,
        Equiv.symm_apply_apply] using hEq
      exact Finset.mem_image.mpr ⟨k, hk, e.injective hEq'⟩
    · intro ha
      obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp ha
      refine Finset.mem_image.mpr ⟨d j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩
      simp [hEq]
  change (allowed (f t) ∧ f t ∉ earlier.image f) ↔
    (allowed' ((e ∘ f ∘ d.symm) (d t)) ∧
      (e ∘ f ∘ d.symm) (d t) ∉ (earlier.map d.toEmbedding).image (e ∘ f ∘ d.symm))
  rw [ht, he, h (f t)]

end FreshAssignments

namespace RankTwo

variable (β γ : Type*) [Fintype β]

/-- Earlier labels in the rank-two model are the left part of the fixed block. -/
def comparisonEarlier : Finset ((β ⊕ Unit) ⊕ γ) :=
  Finset.univ.map (Function.Embedding.inl.trans Function.Embedding.inl)

local notation "t₀" => (Sum.inl (Sum.inr ()) : (β ⊕ Unit) ⊕ γ)
local notation "prior" => comparisonEarlier β γ

private theorem mem_comparisonEarlier (j : (β ⊕ Unit) ⊕ γ) :
    j ∈ prior ↔ ∃ b : β, j = Sum.inl (Sum.inl b) := by
  rw [comparisonEarlier, Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩

private theorem freshAssignmentFamily_model (i : Fin 2) :
    freshAssignmentFamily (Fin 2) ((β ⊕ Unit) ⊕ γ) (fun u ↦ u = i) prior t₀ =
      Set.range (Sum.elim (Sum.elim (fun _ : β ↦ exchangeLabel i) (fun _ : Unit ↦ i))) := by
  ext f
  constructor
  · intro hf
    have hfT : f t₀ = i := hf.1
    have hOlder (b : β) : f (Sum.inl (Sum.inl b)) = exchangeLabel i := by
      have hne : f (Sum.inl (Sum.inl b)) ≠ i := fun he ↦ hf.2
        (Finset.mem_image.mpr ⟨_, (mem_comparisonEarlier β γ _).mpr ⟨b, rfl⟩, he.trans hfT.symm⟩)
      generalize f (Sum.inl (Sum.inl b)) = j at hne ⊢
      fin_cases i <;> fin_cases j <;> simp_all
    refine ⟨f ∘ Sum.inr, ?_⟩
    funext j
    rcases j with (b | u) | j
    · exact (hOlder b).symm
    · cases u
      exact hfT.symm
    · rfl
  · rintro ⟨g, rfl⟩
    refine ⟨rfl, ?_⟩
    intro hm
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    obtain ⟨b, rfl⟩ := (mem_comparisonEarlier β γ j).mp hj
    change exchangeLabel i = i at he
    fin_cases i <;> simp_all

variable (K : Type*) [Field K]

private theorem comparisonEarlier_insert [DecidableEq β] [DecidableEq γ] :
    insert t₀ prior = prefixFromLeft (β ⊕ Unit) γ := by
  ext j
  rw [Finset.mem_insert, mem_comparisonEarlier]
  constructor
  · rintro (rfl | ⟨b, rfl⟩)
    · exact Finset.mem_map.mpr ⟨Sum.inr (), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_map.mpr ⟨Sum.inl b, Finset.mem_univ _, rfl⟩
  · intro hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj
    cases u with
    | inl b => exact Or.inr ⟨b, rfl⟩
    | inr u => cases u; exact Or.inl rfl

private theorem model_specialComparison [DecidableEq β] [DecidableEq γ] :
    assignmentFamilyCutIdeal K (Fin 2) ((β ⊕ Unit) ⊕ γ)
      (freshAssignmentFamily (Fin 2) ((β ⊕ Unit) ⊕ γ) (fun u ↦ u = 0) prior t₀) (Sum.inr t₀) ⊔
    assignmentFamilyCutIdeal K (Fin 2) ((β ⊕ Unit) ⊕ γ)
      (freshAssignmentFamily (Fin 2) ((β ⊕ Unit) ⊕ γ) (fun u ↦ u ≠ 0) prior t₀) (Sum.inr t₀) =
    assignmentFamilyCutIdeal K (Fin 2) ((β ⊕ Unit) ⊕ γ)
      (freshAssignmentFamily (Fin 2) ((β ⊕ Unit) ⊕ γ) (fun u ↦ u = 0) prior t₀) (Sum.inr t₀) ⊔
    arrangementIdeal K (Fin 2) ((β ⊕ Unit) ⊕ γ) 1 {0} (insert t₀ prior) := by
  have heq : (fun u : Fin 2 ↦ u ≠ 0) = (fun u : Fin 2 ↦ u = 1) := by
    funext u
    fin_cases u <;> simp
  rw [heq, freshAssignmentFamily_model, freshAssignmentFamily_model,
    assignmentFamilyCutIdeal_fixedLabel, assignmentFamilyCutIdeal_fixedLabel, comparisonEarlier_insert]
  simpa [exchangeLabel_zero, exchangeLabel_one] using rotatedSpecial_intersection_rankTwo K β γ

variable {κ : Type*} [DecidableEq κ]

/-- The scheme-theoretic comparison of Haiman's equation (141) in the rank-two polygraph, with
the distinguished added label outside the chosen earlier labels. -/
theorem rotatedSpecialComparison_rankTwo (i : Fin 2) (earlier : Finset κ) (t : κ) (ht : t ∉ earlier) :
    assignmentFamilyCutIdeal K (Fin 2) κ (freshAssignmentFamily (Fin 2) κ (fun u ↦ u = i) earlier t) (.inr t) ⊔
      assignmentFamilyCutIdeal K (Fin 2) κ (freshAssignmentFamily (Fin 2) κ (fun u ↦ u ≠ i) earlier t) (.inr t) =
    assignmentFamilyCutIdeal K (Fin 2) κ (freshAssignmentFamily (Fin 2) κ (fun u ↦ u = i) earlier t) (.inr t) ⊔
      arrangementIdeal K (Fin 2) κ 1 {i} (insert t earlier) := by
  classical
  let E₀ := {j : κ // j ∈ earlier}
  let E₁ := {j : κ // j ∉ earlier ∧ j ≠ t}
  let d : κ ≃ (E₀ ⊕ Unit) ⊕ E₁ :=
    (splitAroundAdded earlier t ht).trans (Equiv.sumAssoc E₀ Unit E₁).symm
  let e : Fin 2 ≃ Fin 2 := Equiv.swap i 0
  let E := polygraphRelabelEquiv K κ e d
  have hCoord (u : Fin 2) : u = i ↔ e u = 0 := by
    have hi : e i = 0 := Equiv.swap_apply_left i 0
    rw [← hi]
    exact e.injective.eq_iff.symm
  have hNew : d t = Sum.inl (Sum.inr ()) := by
    change (Equiv.sumAssoc E₀ Unit E₁).symm (splitAroundAdded earlier t ht t) = _
    rw [splitAroundAdded_at]
    rfl
  have hOld : earlier.map d.toEmbedding = comparisonEarlier E₀ E₁ := by
    ext x
    rw [mem_comparisonEarlier]
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨⟨j, hj⟩, by simp [d, splitAroundAdded_mem earlier t ht j hj]⟩
    · rintro ⟨j, rfl⟩
      refine Finset.mem_map.mpr ⟨j.val, j.property, ?_⟩
      simp [d, splitAroundAdded_mem earlier t ht j.val j.property]
  have hOrig : ({i} : Finset (Fin 2)).map e.toEmbedding = {0} := by
    simp [e, Equiv.swap_apply_left]
  apply (E.toRingEquiv.idealComapOrderIso.symm).injective
  have hIdealMap (I : Ideal (CoordinateRing K (Fin 2) κ)) :
      E.toRingEquiv.idealComapOrderIso.symm I = I.map E.toRingHom := rfl
  rw [hIdealMap, hIdealMap, Ideal.map_sup, Ideal.map_sup]
  have hLeft := map_assignmentFamilyCutIdeal_polygraphRelabelEquiv K e d _ _
    (mem_freshAssignmentFamily_relabel_iff (Fin 2) κ e d _ (fun u ↦ u = 0) hCoord earlier t) (.inr t)
  have hRight := map_assignmentFamilyCutIdeal_polygraphRelabelEquiv K e d _ _
    (mem_freshAssignmentFamily_relabel_iff (Fin 2) κ e d _ (fun u ↦ u ≠ 0) (fun u ↦ (hCoord u).not) earlier t) (.inr t)
  have hY := map_arrangementIdeal_polygraphRelabelEquiv K κ e d 1 ({i} : Finset (Fin 2)) (insert t earlier)
  change _ = _ at hLeft hRight hY
  rw [hLeft, hRight, hY]
  simp only [Sum.map_inr, hOrig, Finset.map_insert, Equiv.toEmbedding_apply, hNew, hOld]
  exact model_specialComparison E₀ E₁ K

end RankTwo
end QtSelection.Geometry.Polygraph
