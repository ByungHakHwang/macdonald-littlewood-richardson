import QtSelection.Geometry.Polygraph.AssignmentFamilyCuts
import QtSelection.Geometry.Polygraph.OriginalTypeRelabel
import QtSelection.Geometry.Polygraph.RankTwoFixedAssignmentIntersection

/-!
# Relabelling prescribed assignment-family cuts
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] {ι ι' κ κ' : Type*}

theorem restrict_polygraphRelabelEquiv (e : ι ≃ ι') (d : κ ≃ κ') (f : κ → ι)
    (p : CoordinateRing R ι κ) :
    restrict R ι' κ' (e ∘ f ∘ d.symm) (polygraphRelabelEquiv R κ e d p) =
      originalOrderedRelabelEquiv R e (restrict R ι κ f p) := by
  rw [polygraphRelabelEquiv, AlgEquiv.trans_apply, restrict_addedRelabelEquiv]
  have h : (e ∘ f ∘ d.symm) ∘ d = e ∘ f := by
    funext j
    simp
  rw [h, restrict_originalRelabelEquiv]

/-- Transport the assignments of a specified family along both labelling equivalences. -/
theorem map_assignmentFamilyIdeal_polygraphRelabelEquiv (e : ι ≃ ι') (d : κ ≃ κ')
    (s : Set (κ → ι)) (s' : Set (κ' → ι'))
    (h : ∀ f : κ → ι, f ∈ s ↔ e ∘ f ∘ d.symm ∈ s') :
    (assignmentFamilyIdeal R ι κ s).map (polygraphRelabelEquiv R κ e d).toRingHom =
      assignmentFamilyIdeal R ι' κ' s' := by
  let E := polygraphRelabelEquiv R κ e d
  ext p
  obtain ⟨a, rfl⟩ := E.surjective p
  have hMap : E a ∈ (assignmentFamilyIdeal R ι κ s).map E.toRingHom ↔
      a ∈ assignmentFamilyIdeal R ι κ s := Ideal.apply_mem_of_equiv_iff (f := E.toRingEquiv)
  change E a ∈ (assignmentFamilyIdeal R ι κ s).map E.toRingHom ↔ _
  rw [hMap, assignmentFamilyIdeal, assignmentFamilyIdeal, Ideal.mem_iInf, Ideal.mem_iInf]
  constructor
  · intro ha f'
    let f := e.symm ∘ f'.val ∘ d
    have hPre : e ∘ f ∘ d.symm = f'.val := by
      funext j
      simp [f]
    have hf : f ∈ s := (h f).mpr (hPre.symm ▸ f'.property)
    have he : restrict R ι κ f a = 0 := ha ⟨f, hf⟩
    change restrict R ι' κ' f'.val (polygraphRelabelEquiv R κ e d a) = 0
    rw [← hPre, restrict_polygraphRelabelEquiv, he, map_zero]
  · intro hp f
    have hf' : e ∘ f.val ∘ d.symm ∈ s' := (h f.val).mp f.property
    have he : restrict R ι' κ' (e ∘ f.val ∘ d.symm) (polygraphRelabelEquiv R κ e d a) = 0 :=
      hp ⟨_, hf'⟩
    rw [restrict_polygraphRelabelEquiv] at he
    exact (originalOrderedRelabelEquiv R e).injective (he.trans ((originalOrderedRelabelEquiv R e).map_zero).symm)

theorem polygraphRelabelEquiv_horizontalVariable (e : ι ≃ ι') (d : κ ≃ κ') (c : ι ⊕ κ) :
    polygraphRelabelEquiv R κ e d
        (Ideal.Quotient.mk (relations R ι κ) (horizontalVariable R ι κ c)) =
      Ideal.Quotient.mk (relations R ι' κ') (horizontalVariable R ι' κ' (Sum.map e d c)) := by
  cases c with
  | inl i => simp [polygraphRelabelEquiv, horizontalVariable]
  | inr j => simp [polygraphRelabelEquiv, horizontalVariable]

/-- Relabelling preserves both the selected family and its prescribed horizontal coordinate. -/
theorem map_assignmentFamilyCutIdeal_polygraphRelabelEquiv (e : ι ≃ ι') (d : κ ≃ κ')
    (s : Set (κ → ι)) (s' : Set (κ' → ι'))
    (h : ∀ f : κ → ι, f ∈ s ↔ e ∘ f ∘ d.symm ∈ s') (c : ι ⊕ κ) :
    (assignmentFamilyCutIdeal R ι κ s c).map (polygraphRelabelEquiv R κ e d).toRingHom =
      assignmentFamilyCutIdeal R ι' κ' s' (Sum.map e d c) := by
  rw [assignmentFamilyCutIdeal, Ideal.map_sup, map_assignmentFamilyIdeal_polygraphRelabelEquiv R e d s s' h,
    Ideal.map_span, Set.image_singleton, assignmentFamilyCutIdeal]
  rw [show (polygraphRelabelEquiv R κ e d).toRingHom
      (Ideal.Quotient.mk (relations R ι κ) (horizontalVariable R ι κ c)) = _ from
    polygraphRelabelEquiv_horizontalVariable R e d c]

variable (ι κ₀ κ₁ : Type*) [DecidableEq ι]

/-- If the horizontal coordinate belongs to a fixed added label, cutting it is
the same as cutting its assigned original coordinate. -/
theorem assignmentFamilyCutIdeal_fixedLabel (h : κ₀ → ι) (j : κ₀) :
    assignmentFamilyCutIdeal R ι (κ₀ ⊕ κ₁) (Set.range (Sum.elim h)) (Sum.inr (.inl j)) =
      fixedAssignmentOriginalCut R ι κ₀ κ₁ h (h j) := by
  ext a
  rw [mem_assignmentFamilyCutIdeal_iff, fixedAssignmentOriginalCut_eq_sectionIntersection, Ideal.mem_iInf]
  constructor
  · intro hmem f
    exact hmem ⟨Sum.elim h f, ⟨f, rfl⟩⟩
  · intro hmem f
    obtain ⟨f, g, rfl⟩ := f
    exact hmem g

end QtSelection.Geometry.Polygraph
