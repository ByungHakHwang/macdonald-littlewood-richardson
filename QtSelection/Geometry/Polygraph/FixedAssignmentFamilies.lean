import QtSelection.Geometry.Polygraph.FixedAssignments
import QtSelection.Geometry.Polygraph.HorizontalCoordinateRadical

/-!
# Eliminating fixed added labels in a family of assignment sections
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ₀ κ₁ : Type*)

local notation "P" => AmbientRing R ι (κ₀ ⊕ κ₁)
local notation "Q" => AmbientRing R ι κ₁

/-- Extend every section in the family by the same assignments on the left group. -/
def fixedAssignmentFamily (h : κ₀ → ι) (s : Set (κ₁ → ι)) : Set (κ₀ ⊕ κ₁ → ι) :=
  (Sum.elim h) '' s

variable (h : κ₀ → ι) (s : Set (κ₁ → ι))

local notation "F" => fixedAssignmentFamily ι κ₀ κ₁ h s
local notation "I" => assignmentFamilyRelations R ι (κ₀ ⊕ κ₁) F
local notation "J" => assignmentFamilyRelations R ι κ₁ s

private def substituteFixedAddedAmbient : P →ₐ[R] Q :=
  rename (fixedAddedSubstitution ι κ₀ κ₁ h)

private theorem sectionEval_substituteFixedAddedAmbient (f : κ₁ → ι) :
    (sectionEval R ι κ₁ f).comp (substituteFixedAddedAmbient R ι κ₀ κ₁ h) =
      sectionEval R ι (κ₀ ⊕ κ₁) (Sum.elim h f) := by
  apply algHom_ext
  rintro (v | ⟨j | j, b⟩) <;> simp [substituteFixedAddedAmbient, fixedAddedSubstitution]

/-- Evaluate the remaining labels on a section after restoring the fixed labels. -/
theorem restrict_fixAddedLabels (f : κ₁ → ι) (a : CoordinateRing R ι (κ₀ ⊕ κ₁)) :
    restrict R ι κ₁ f (fixAddedLabels R ι κ₀ κ₁ h a) =
      restrict R ι (κ₀ ⊕ κ₁) (Sum.elim h f) a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [fixAddedLabels_mk]
  exact DFunLike.congr_fun (sectionEval_substituteFixedAddedAmbient R ι κ₀ κ₁ h f) p

private def projectFixedAssignmentFamily : P →ₐ[R] (Q ⧸ J) :=
  (Ideal.Quotient.mkₐ R J).comp (substituteFixedAddedAmbient R ι κ₀ κ₁ h)

private theorem projectFixedAssignmentFamily_ker :
    RingHom.ker (projectFixedAssignmentFamily R ι κ₀ κ₁ h s).toRingHom = I := by
  ext p
  change Ideal.Quotient.mk J (substituteFixedAddedAmbient R ι κ₀ κ₁ h p) = 0 ↔ p ∈ I
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_assignmentFamilyRelations_iff, mem_assignmentFamilyRelations_iff]
  constructor
  · intro hp
    rintro ⟨f, g, hg, rfl⟩
    exact (DFunLike.congr_fun (sectionEval_substituteFixedAddedAmbient R ι κ₀ κ₁ h g) p).symm.trans
      (hp ⟨g, hg⟩)
  · intro hp g
    exact (DFunLike.congr_fun (sectionEval_substituteFixedAddedAmbient R ι κ₀ κ₁ h g.val) p).trans
      (hp ⟨Sum.elim h g.val, ⟨g.val, g.property, rfl⟩⟩)

private theorem projectFixedAssignmentFamily_surjective :
    Function.Surjective (projectFixedAssignmentFamily R ι κ₀ κ₁ h s) := by
  intro z
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨rename (retainedAddedVariable ι κ₀ κ₁) q, ?_⟩
  change Ideal.Quotient.mk J
    (rename (fixedAddedSubstitution ι κ₀ κ₁ h) (rename (retainedAddedVariable ι κ₀ κ₁) q)) = _
  rw [rename_rename]
  have hh : fixedAddedSubstitution ι κ₀ κ₁ h ∘ retainedAddedVariable ι κ₀ κ₁ = id := by
    funext v
    rcases v with v | ⟨i, b⟩ <;> rfl
  rw [hh, rename_id_apply]

/-- Forget the fixed added coordinates in the actual coordinate ring of the family. -/
def fixedAssignmentFamilyEquiv : (P ⧸ I) ≃ₐ[R] (Q ⧸ J) :=
  (Ideal.quotientEquivAlgOfEq R (projectFixedAssignmentFamily_ker R ι κ₀ κ₁ h s).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (projectFixedAssignmentFamily_surjective R ι κ₀ κ₁ h s))

@[simp]
theorem fixedAssignmentFamilyEquiv_mk (p : P) :
    fixedAssignmentFamilyEquiv R ι κ₀ κ₁ h s (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk J (rename (fixedAddedSubstitution ι κ₀ κ₁ h) p) := by
  rfl

@[simp]
theorem fixedAssignmentFamilyEquiv_original (i : ι) (b : Bool) :
    fixedAssignmentFamilyEquiv R ι κ₀ κ₁ h s (Ideal.Quotient.mk I (X (.inl (i, b)))) =
      Ideal.Quotient.mk J (X (.inl (i, b))) := by
  simp [fixedAddedSubstitution]

@[simp]
theorem fixedAssignmentFamilyEquiv_fixed (j : κ₀) (b : Bool) :
    fixedAssignmentFamilyEquiv R ι κ₀ κ₁ h s (Ideal.Quotient.mk I (X (.inr (.inl j, b)))) =
      Ideal.Quotient.mk J (X (.inl (h j, b))) := by
  simp [fixedAddedSubstitution]

@[simp]
theorem fixedAssignmentFamilyEquiv_retained (j : κ₁) (b : Bool) :
    fixedAssignmentFamilyEquiv R ι κ₀ κ₁ h s (Ideal.Quotient.mk I (X (.inr (.inr j, b)))) =
      Ideal.Quotient.mk J (X (.inr (j, b))) := by
  simp [fixedAddedSubstitution]

end QtSelection.Geometry.Polygraph
