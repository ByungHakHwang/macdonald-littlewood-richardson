import QtSelection.Geometry.Polygraph.OneCollisionRadical
import QtSelection.Geometry.Polygraph.OneActiveArrangementDecomposition
import QtSelection.Geometry.Polygraph.FamilyCutRelabel

/-!
# Prefix arrangements after restricting to a one-collision component
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] {ι κ α : Type*}
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable (e : ι ≃ α ⊕ Fin 2) (g : κ → α ⊕ Unit)

local notation "group" => oneActiveGrouping α (Fin 2) ∘ e
local notation "F" => Set.ofPred (fun f : κ → ι ↦ group ∘ f = g)
local notation "β" => OutsideAdded g
local notation "γ" => InsideAdded g
local notation "d" => splitGroupedAdded g
local notation "h" => groupedOutsideValue g
local notation "F'" => oneActiveFamily α (Fin 2) β γ h
local notation "E" => polygraphRelabelEquiv K κ e d
local notation "q" => assignmentFamilyQuotientMap K (α ⊕ Fin 2) (β ⊕ γ) F'
local notation "P" => MvPolynomial (α × Bool) (CoordinateRing K (Fin 2) γ)

instance outsideAddedDecidableEq : DecidableEq β :=
  inferInstanceAs (DecidableEq {j : κ // ∃ a : α, g j = Sum.inl a})

instance insideAddedDecidableEq : DecidableEq γ :=
  inferInstanceAs (DecidableEq {j : κ // g j = Sum.inr ()})

/-- The map of the full ring to the polynomial ring that describes one grouped assignment. -/
def oneCollisionPrefixProjection : CoordinateRing K ι κ →+* P :=
  ((oneActivePolynomialEquiv K α (Fin 2) β γ h).toRingHom.comp (q).toRingHom).comp (E).toRingHom

/-- The one-collision component has the polynomial presentation used by the
section-cut calculation. -/
def oneCollisionComponentPresentation : AssignmentFamilyCoordinateRing K ι κ F ≃ₐ[K] P :=
  (quotientAssignmentFamilyIdealEquiv K ι κ F).symm.trans <|
    (Ideal.quotientEquivAlg _ _ E
      (map_assignmentFamilyIdeal_polygraphRelabelEquiv K e d F F'
        (oneActiveFamily_relabel_membership e g)).symm).trans <|
      (quotientAssignmentFamilyIdealEquiv K (α ⊕ Fin 2) (β ⊕ γ) F').trans
        (oneActivePolynomialEquiv K α (Fin 2) β γ h)

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq α] in
theorem oneCollisionComponentPresentation_apply (a : CoordinateRing K ι κ) :
    oneCollisionComponentPresentation K e g (assignmentFamilyQuotientMap K ι κ F a) =
      oneCollisionPrefixProjection K e g a := by
  have hq : quotientAssignmentFamilyIdealEquiv K ι κ F (Ideal.Quotient.mk (assignmentFamilyIdeal K ι κ F) a) =
      assignmentFamilyQuotientMap K ι κ F a := rfl
  rw [← hq, oneCollisionComponentPresentation, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    AlgEquiv.trans_apply]
  rfl

/-- Restriction of a filtered arrangement becomes the polynomial decomposition
of Haiman's equation (100) after relabelling the original and added sets. -/
theorem map_oneCollisionFilteredArrangement_eq_decomposition (m : ℕ) (original : Finset ι)
    (added : Finset κ) :
    (filteredArrangementIdeal K ι κ m original added F).map (oneCollisionPrefixProjection K e g) =
      oneActiveArrangementDecomposition K α (Fin 2) β γ h
        (added.map (d).toEmbedding).toLeft (added.map (d).toEmbedding).toRight m
        (original.map e.toEmbedding) := by
  rw [oneCollisionPrefixProjection, ← Ideal.map_map,
    map_filteredArrangementIdeal_polygraphRelabelEquiv K ι κ e d m original added F F'
      (oneActiveFamily_relabel_membership e g)]
  simpa only [addedLabels_form_split] using
    map_oneActiveFilteredArrangement_eq_decomposition K α (Fin 2) β γ h
      (added.map (d).toEmbedding).toLeft (added.map (d).toEmbedding).toRight m (original.map e.toEmbedding)

/-- The same filtered ideal after quotienting to its chosen assignment family. -/
theorem map_oneCollisionFamilyIdeal_eq_decomposition (m : ℕ) (original : Finset ι) (added : Finset κ) :
    (((filteredArrangementIdeal K ι κ m original added F).map
      (assignmentFamilyQuotientMap K ι κ F).toRingHom).map (oneCollisionComponentPresentation K e g).toRingHom) =
      oneActiveArrangementDecomposition K α (Fin 2) β γ h
        (added.map (d).toEmbedding).toLeft (added.map (d).toEmbedding).toRight m
        (original.map e.toEmbedding) := by
  rw [Ideal.map_map]
  have hP : (oneCollisionComponentPresentation K e g).toRingHom.comp
      (assignmentFamilyQuotientMap K ι κ F).toRingHom = oneCollisionPrefixProjection K e g :=
    RingHom.ext (oneCollisionComponentPresentation_apply K e g)
  rw [hP, map_oneCollisionFilteredArrangement_eq_decomposition]

variable [LinearOrder κ]

/-- The inherited ordering of the additional labels in the active cluster. -/
instance insideAddedLinearOrder : LinearOrder γ :=
  inferInstanceAs (LinearOrder {j : κ // g j = Sum.inr ()})

omit [DecidableEq κ] [DecidableEq α] in
/-- Intersecting a lower set of added labels with the active cluster gives a lower set. -/
theorem isLowerSet_toRight_splitGroupedAdded (s : Finset κ) (hs : IsLowerSet (s : Set κ)) :
    IsLowerSet ((s.map (d).toEmbedding).toRight : Set γ) := by
  intro j i hij hj
  have hMem (a : γ) : a ∈ (s.map (d).toEmbedding).toRight ↔ a.val ∈ s := by
    rw [Finset.mem_toRight, Finset.mem_map_equiv]
    rfl
  exact (hMem i).mpr (hs (show i.val ≤ j.val from hij) ((hMem j).mp hj))

variable [LinearOrder ι]

/-- For a collision pair taken in increasing order, original prefixes also
restrict to prefixes on the two active labels. -/
theorem isLowerSet_toRight_splitOriginalPair (l r : ι) (hlr : l < r)
    (s : Finset ι) (hs : IsLowerSet (s : Set ι)) :
    IsLowerSet ((s.map (splitOriginalPair l r hlr.ne).toEmbedding).toRight : Set (Fin 2)) := by
  let d₀ := splitOriginalPair l r hlr.ne
  have h0 : d₀.symm (Sum.inr 0) = l := d₀.injective (by
    rw [d₀.apply_symm_apply]
    exact (splitOriginalPair_left l r hlr.ne).symm)
  have h1 : d₀.symm (Sum.inr 1) = r := d₀.injective (by
    rw [d₀.apply_symm_apply]
    exact (splitOriginalPair_right l r hlr.ne).symm)
  have hMono : Monotone (fun i : Fin 2 ↦ d₀.symm (Sum.inr i)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · change d₀.symm (Sum.inr 0) ≤ d₀.symm (Sum.inr 1)
      rw [h0, h1]
      exact hlr.le
    · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hij |>.elim
    · rfl
  intro j i hij hj
  have hMem (a : Fin 2) : a ∈ (s.map d₀.toEmbedding).toRight ↔ d₀.symm (Sum.inr a) ∈ s := by
    rw [Finset.mem_toRight, Finset.mem_map_equiv]
  exact (hMem i).mpr (hs (hMono hij) ((hMem j).mp hj))

end QtSelection.Geometry.Polygraph
