import QtSelection.Geometry.Polygraph.FixedAssignmentFamilies
import QtSelection.Geometry.Polygraph.OutsideOriginalPolynomial

/-!
# Coordinate ring of a grouped assignment with one active cluster
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (α ι β κ : Type*)

local notation "A" => AssignmentFamilyCoordinateRing R (α ⊕ ι) (β ⊕ κ)
local notation "P" => AmbientRing R (α ⊕ ι) (β ⊕ κ)
local notation "W" => CoordinateRing R ι κ

/-- Outside the active cluster, every original label gets its own group. -/
def oneActiveGrouping : α ⊕ ι → α ⊕ Unit :=
  Sum.map id (fun _ ↦ ())

/-- The assignments of the fixed additional labels and of the active ones to groups. -/
def oneActiveAssignment (h : β → α) : β ⊕ κ → α ⊕ Unit :=
  Sum.elim (Sum.inl ∘ h) (fun _ ↦ Sum.inr ())

/-- The family of assignment sections with this fixed grouped assignment. -/
def oneActiveFamily (h : β → α) : Set (β ⊕ κ → α ⊕ ι) :=
  {f | oneActiveGrouping α ι ∘ f = oneActiveAssignment α β κ h}

variable (h : β → α)

theorem oneActiveFamily_eq_fixedInside :
    oneActiveFamily α ι β κ h =
      fixedAssignmentFamily (α ⊕ ι) β κ (Sum.inl ∘ h) (insideAssignmentFamily α ι κ) := by
  ext f
  constructor
  · intro hf
    have hf₀ (j : β) : f (Sum.inl j) = Sum.inl (h j) := by
      have hj := congrFun hf (Sum.inl j)
      change oneActiveGrouping α ι (f (.inl j)) = Sum.inl (h j) at hj
      cases he : f (Sum.inl j) with
      | inl a => simpa [oneActiveGrouping, he] using hj
      | inr a => simp [oneActiveGrouping, he] at hj
    have hf₁ (j : κ) : ∃ a : ι, f (Sum.inr j) = Sum.inr a := by
      have hj := congrFun hf (Sum.inr j)
      change oneActiveGrouping α ι (f (Sum.inr j)) = Sum.inr () at hj
      cases he : f (Sum.inr j) with
      | inl a => simp [oneActiveGrouping, he] at hj
      | inr a => exact ⟨a, rfl⟩
    choose g hg using hf₁
    refine ⟨Sum.inr ∘ g, ⟨g, rfl⟩, ?_⟩
    funext j
    cases j with
    | inl j => exact (hf₀ j).symm
    | inr j => exact (hg j).symm
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    funext j
    cases j <;> rfl

local notation "F" => oneActiveFamily α ι β κ h
local notation "I" => assignmentFamilyRelations R (α ⊕ ι) (β ⊕ κ) F
local notation "q" => Ideal.Quotient.mk I
local notation "qW" => Ideal.Quotient.mk (relations R ι κ)

/-- The component with one active cluster is a polygraph of that cluster
with independent ordered coordinates for the other original labels. -/
def oneActivePolynomialEquiv : A F ≃ₐ[R] MvPolynomial (α × Bool) W :=
  (Ideal.quotientEquivAlgOfEq R (congrArg (assignmentFamilyRelations R (α ⊕ ι) (β ⊕ κ))
    (oneActiveFamily_eq_fixedInside α ι β κ h))).trans
    ((fixedAssignmentFamilyEquiv R (α ⊕ ι) β κ (Sum.inl ∘ h) (insideAssignmentFamily α ι κ)).trans
      (outsideOriginalPolynomialEquiv R α ι κ))

@[simp]
theorem oneActivePolynomialEquiv_X_outside (i : α) (b : Bool) :
    oneActivePolynomialEquiv R α ι β κ h (q (X (.inl (.inl i, b)))) = X (i, b) := by
  simp [oneActivePolynomialEquiv, fixedAddedSubstitution]

@[simp]
theorem oneActivePolynomialEquiv_X_inside (i : ι) (b : Bool) :
    oneActivePolynomialEquiv R α ι β κ h (q (X (.inl (.inr i, b)))) = C (qW (X (.inl (i, b)))) := by
  simp [oneActivePolynomialEquiv, fixedAddedSubstitution, originalCoordinates]

@[simp]
theorem oneActivePolynomialEquiv_X_fixed (j : β) (b : Bool) :
    oneActivePolynomialEquiv R α ι β κ h (q (X (.inr (.inl j, b)))) = X (h j, b) := by
  simp [oneActivePolynomialEquiv, fixedAddedSubstitution]

@[simp]
theorem oneActivePolynomialEquiv_X_active (j : κ) (b : Bool) :
    oneActivePolynomialEquiv R α ι β κ h (q (X (.inr (.inr j, b)))) = C (qW (X (.inr (j, b)))) := by
  simp [oneActivePolynomialEquiv, fixedAddedSubstitution, additionalCoordinate]

/-- Restore the globally labelled assignment represented by an active-cluster assignment. -/
def oneActiveExtendAssignment (f : κ → ι) : (β ⊕ κ) → (α ⊕ ι) :=
  Sum.elim (Sum.inl ∘ h) (Sum.inr ∘ f)

theorem oneActiveExtendAssignment_mem (f : κ → ι) : oneActiveExtendAssignment α ι β κ h f ∈ F := by
  funext j
  cases j <;> rfl

/-- Restrict the actual grouped assignment-family ring to a selected section. -/
def oneActiveSectionEval (f : κ → ι) : A F →ₐ[R] OrderedRing R (α ⊕ ι) :=
  Ideal.Quotient.liftₐ I (sectionEval R (α ⊕ ι) (β ⊕ κ) (oneActiveExtendAssignment α ι β κ h f))
    fun p hp ↦ (mem_assignmentFamilyRelations_iff R (α ⊕ ι) (β ⊕ κ) F p).mp hp
      ⟨_, oneActiveExtendAssignment_mem α ι β κ h f⟩

@[simp]
theorem oneActiveSectionEval_mk (f : κ → ι) (p : P) :
    oneActiveSectionEval R α ι β κ h f (q p) =
      sectionEval R (α ⊕ ι) (β ⊕ κ) (oneActiveExtendAssignment α ι β κ h f) p := rfl

/-- The split model sends section evaluation to coefficientwise section evaluation on the cluster. -/
theorem outsideOrderedPolynomialEquiv_oneActiveSectionEval (f : κ → ι) (p : A F) :
    outsideOrderedPolynomialEquiv R α ι (oneActiveSectionEval R α ι β κ h f p) =
      MvPolynomial.map (restrict R ι κ f).toRingHom (oneActivePolynomialEquiv R α ι β κ h p) := by
  let qA := Ideal.Quotient.mkₐ R I
  have he : ((outsideOrderedPolynomialEquiv R α ι).toAlgHom.comp
        (oneActiveSectionEval R α ι β κ h f)).comp qA =
      ((mapAlgHom (restrict R ι κ f)).comp (oneActivePolynomialEquiv R α ι β κ h).toAlgHom).comp qA := by
    apply algHom_ext
    rintro (⟨i | i, b⟩ | ⟨j | j, b⟩) <;>
      simp [qA, oneActiveExtendAssignment]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective p
  exact DFunLike.congr_fun he a

variable [DecidableEq α] [DecidableEq ι]

/-- In the split ordered ring, killing an active horizontal coordinate acts on the coefficients. -/
theorem outsideOrderedPolynomialEquiv_erase_inside (i : ι) (p : OrderedRing R (α ⊕ ι)) :
    outsideOrderedPolynomialEquiv R α ι (eraseHorizontal R (α ⊕ ι) {Sum.inr i} p) =
      MvPolynomial.map (eraseHorizontal R ι {i}).toRingHom (outsideOrderedPolynomialEquiv R α ι p) := by
  have hEq : (outsideOrderedPolynomialEquiv R α ι).toAlgHom.comp (eraseHorizontal R (α ⊕ ι) {Sum.inr i}) =
      (mapAlgHom (eraseHorizontal R ι {i})).comp (outsideOrderedPolynomialEquiv R α ι).toAlgHom := by
    apply algHom_ext
    rintro ⟨j | j, b⟩
    · cases b <;> simp
    · cases b
      · by_cases hj : j = i <;> simp [hj]
      · simp
  exact DFunLike.congr_fun hEq p

end QtSelection.Geometry.Polygraph
