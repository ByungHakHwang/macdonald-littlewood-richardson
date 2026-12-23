import QtSelection.Geometry.Polygraph.HorizontalCoordinateRadical
import QtSelection.Geometry.Polygraph.Finite

/-!
# Polynomial factors from unused original labels

When all additional points are assigned to the same chosen set of original
labels, the other original coordinates give an independent polynomial factor.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (α ι κ : Type*)

local notation "P" => AmbientRing R (α ⊕ ι) κ
local notation "Q" => AmbientRing R ι κ
local notation "U" => (α × Bool)
local notation "W" => CoordinateRing R ι κ

/-- The family of assignments whose image uses only the original labels in the right summand. -/
def insideAssignmentFamily : Set (κ → α ⊕ ι) := Set.range fun g : κ → ι ↦ Sum.inr ∘ g

local notation "F" => insideAssignmentFamily α ι κ

private def outsideAmbientVariableEquiv :
    ((α ⊕ ι) × Bool) ⊕ (κ × Bool) ≃ U ⊕ ((ι × Bool) ⊕ (κ × Bool)) :=
  (Equiv.sumCongr (Equiv.sumProdDistrib α ι Bool) (Equiv.refl (κ × Bool))).trans
    (Equiv.sumAssoc U (ι × Bool) (κ × Bool))

private def outsideAmbientSplit : P ≃ₐ[R] MvPolynomial U Q :=
  (renameEquiv R (outsideAmbientVariableEquiv α ι κ)).trans
    (sumAlgEquiv R U ((ι × Bool) ⊕ (κ × Bool)))

private def outsideOrderedSplit : OrderedRing R (α ⊕ ι) ≃ₐ[R] MvPolynomial U (OrderedRing R ι) :=
  (renameEquiv R (Equiv.sumProdDistrib α ι Bool)).trans (sumAlgEquiv R U (ι × Bool))

@[simp]
private theorem outsideAmbientSplit_X_outside (i : α) (b : Bool) :
    outsideAmbientSplit R α ι κ (X (.inl (.inl i, b))) = X (i, b) := by
  change sumAlgEquiv R U ((ι × Bool) ⊕ (κ × Bool))
    (rename (outsideAmbientVariableEquiv α ι κ) (X (.inl (.inl i, b)))) = _
  rw [rename_X]
  exact sumAlgEquiv_X_inl R U ((ι × Bool) ⊕ (κ × Bool)) (i, b)

@[simp]
private theorem outsideAmbientSplit_X_inside (i : ι) (b : Bool) :
    outsideAmbientSplit R α ι κ (X (.inl (.inr i, b))) = C (X (.inl (i, b))) := by
  change sumAlgEquiv R U ((ι × Bool) ⊕ (κ × Bool))
    (rename (outsideAmbientVariableEquiv α ι κ) (X (.inl (.inr i, b)))) = _
  rw [rename_X]
  exact sumAlgEquiv_X_inr R U ((ι × Bool) ⊕ (κ × Bool)) (.inl (i, b))

@[simp]
private theorem outsideAmbientSplit_X_additional (j : κ) (b : Bool) :
    outsideAmbientSplit R α ι κ (X (.inr (j, b))) = C (X (.inr (j, b))) := by
  change sumAlgEquiv R U ((ι × Bool) ⊕ (κ × Bool))
    (rename (outsideAmbientVariableEquiv α ι κ) (X (.inr (j, b)))) = _
  rw [rename_X]
  exact sumAlgEquiv_X_inr R U ((ι × Bool) ⊕ (κ × Bool)) (.inr (j, b))

@[simp]
private theorem outsideOrderedSplit_X_outside (i : α) (b : Bool) :
    outsideOrderedSplit R α ι (X (.inl i, b)) = X (i, b) := by
  change sumAlgEquiv R U (ι × Bool) (rename (Equiv.sumProdDistrib α ι Bool) (X (.inl i, b))) = _
  rw [rename_X]
  exact sumAlgEquiv_X_inl R U (ι × Bool) (i, b)

@[simp]
private theorem outsideOrderedSplit_X_inside (i : ι) (b : Bool) :
    outsideOrderedSplit R α ι (X (.inr i, b)) = C (X (i, b)) := by
  change sumAlgEquiv R U (ι × Bool) (rename (Equiv.sumProdDistrib α ι Bool) (X (.inr i, b))) = _
  rw [rename_X]
  exact sumAlgEquiv_X_inr R U (ι × Bool) (i, b)

private theorem outsideOrderedSplit_comp_sectionEval (g : κ → ι) :
    (outsideOrderedSplit R α ι).toAlgHom.comp (sectionEval R (α ⊕ ι) κ (Sum.inr ∘ g)) =
      (mapAlgHom (sectionEval R ι κ g)).comp (outsideAmbientSplit R α ι κ).toAlgHom := by
  apply MvPolynomial.algHom_ext
  rintro (⟨i | i, b⟩ | ⟨j, b⟩) <;> simp

private theorem outsideOrderedSplit_sectionEval (g : κ → ι) (p : P) :
    outsideOrderedSplit R α ι (sectionEval R (α ⊕ ι) κ (Sum.inr ∘ g) p) =
      map (sectionEval R ι κ g).toRingHom (outsideAmbientSplit R α ι κ p) :=
  DFunLike.congr_fun (outsideOrderedSplit_comp_sectionEval R α ι κ g) p

private def outsideAmbientQuotientMap : P →ₐ[R] MvPolynomial U W :=
  (mapAlgHom (Ideal.Quotient.mkₐ R (relations R ι κ))).comp (outsideAmbientSplit R α ι κ).toAlgHom

private theorem outsideAmbientQuotientMap_eq_zero_iff (p : P) :
    outsideAmbientQuotientMap R α ι κ p = 0 ↔ p ∈ assignmentFamilyRelations R (α ⊕ ι) κ F := by
  let q := outsideAmbientSplit R α ι κ p
  change map (Ideal.Quotient.mk (relations R ι κ)) q = 0 ↔ _
  rw [mem_assignmentFamilyRelations_iff]
  constructor
  · intro hp
    rintro ⟨_, g, rfl⟩
    apply (outsideOrderedSplit R α ι).injective
    rw [map_zero, outsideOrderedSplit_sectionEval]
    apply MvPolynomial.ext
    intro d
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero]
    have hz := congrArg (fun z : MvPolynomial U W ↦ z.coeff d) hp
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at hz
    exact Ideal.mem_iInf.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz) g
  · intro hp
    apply MvPolynomial.ext
    intro d
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_iInf.mpr
    intro g
    have he := hp ⟨Sum.inr ∘ g, ⟨g, rfl⟩⟩
    change sectionEval R (α ⊕ ι) κ (Sum.inr ∘ g) p = 0 at he
    have hz := congrArg (outsideOrderedSplit R α ι) he
    rw [map_zero, outsideOrderedSplit_sectionEval] at hz
    have hd := congrArg (fun z : MvPolynomial U (OrderedRing R ι) ↦ z.coeff d) hz
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at hd
    exact hd

private def outsideOriginalPolynomialHom :
    AssignmentFamilyCoordinateRing R (α ⊕ ι) κ F →ₐ[R] MvPolynomial U W :=
  Ideal.Quotient.liftₐ (assignmentFamilyRelations R (α ⊕ ι) κ F)
    (outsideAmbientQuotientMap R α ι κ)
    fun p hp ↦ (outsideAmbientQuotientMap_eq_zero_iff R α ι κ p).mpr hp

/-- Unused original labels contribute precisely a polynomial factor to the actual union. -/
def outsideOriginalPolynomialEquiv :
    AssignmentFamilyCoordinateRing R (α ⊕ ι) κ F ≃ₐ[R] MvPolynomial U W := by
  let φ := outsideOriginalPolynomialHom R α ι κ
  apply AlgEquiv.ofBijective φ
  constructor
  · apply (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mpr
    apply le_antisymm ?_ bot_le
    intro z hz
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.mem_bot.mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (outsideAmbientQuotientMap_eq_zero_iff R α ι κ p).mp hz
  · have hs : Function.Surjective (outsideAmbientQuotientMap R α ι κ) :=
      (MvPolynomial.map_surjective (Ideal.Quotient.mk (relations R ι κ)) Ideal.Quotient.mk_surjective).comp
        (outsideAmbientSplit R α ι κ).surjective
    intro z
    obtain ⟨p, hp⟩ := hs z
    exact ⟨Ideal.Quotient.mk _ p, hp⟩

@[simp]
theorem outsideOriginalPolynomialEquiv_X_outside (i : α) (b : Bool) :
    outsideOriginalPolynomialEquiv R α ι κ (Ideal.Quotient.mk _ (X (.inl (.inl i, b)))) = X (i, b) := by
  change map (Ideal.Quotient.mk (relations R ι κ))
    (outsideAmbientSplit R α ι κ (X (.inl (.inl i, b)))) = _
  rw [outsideAmbientSplit_X_outside, map_X]

@[simp]
theorem outsideOriginalPolynomialEquiv_X_inside (i : ι) (b : Bool) :
    outsideOriginalPolynomialEquiv R α ι κ (Ideal.Quotient.mk _ (X (.inl (.inr i, b)))) =
      C (originalCoordinates R ι κ (X (i, b))) := by
  change map (Ideal.Quotient.mk (relations R ι κ))
    (outsideAmbientSplit R α ι κ (X (.inl (.inr i, b)))) = _
  rw [outsideAmbientSplit_X_inside, map_C, originalCoordinates, AlgHom.comp_apply, rename_X]
  rfl

@[simp]
theorem outsideOriginalPolynomialEquiv_X_additional (j : κ) (b : Bool) :
    outsideOriginalPolynomialEquiv R α ι κ (Ideal.Quotient.mk _ (X (.inr (j, b)))) =
      C (additionalCoordinate R ι κ (j, b)) := by
  change map (Ideal.Quotient.mk (relations R ι κ))
    (outsideAmbientSplit R α ι κ (X (.inr (j, b)))) = _
  rw [outsideAmbientSplit_X_additional, map_C]
  rfl

/-- Split off the original coordinates outside the active original-label block. -/
def outsideOrderedPolynomialEquiv :
    OrderedRing R (α ⊕ ι) ≃ₐ[R] MvPolynomial (α × Bool) (OrderedRing R ι) :=
  outsideOrderedSplit R α ι

@[simp]
theorem outsideOrderedPolynomialEquiv_X_outside (i : α) (b : Bool) :
    outsideOrderedPolynomialEquiv R α ι (X (.inl i, b)) = X (i, b) :=
  outsideOrderedSplit_X_outside R α ι i b

@[simp]
theorem outsideOrderedPolynomialEquiv_X_inside (i : ι) (b : Bool) :
    outsideOrderedPolynomialEquiv R α ι (X (.inr i, b)) = C (X (i, b)) :=
  outsideOrderedSplit_X_inside R α ι i b

end QtSelection.Geometry.Polygraph
