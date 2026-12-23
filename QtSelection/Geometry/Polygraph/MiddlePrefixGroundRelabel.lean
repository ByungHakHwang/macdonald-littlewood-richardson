import QtSelection.Geometry.Polygraph.ArrangementCyclicShift
import QtSelection.Geometry.Polygraph.MiddlePrefixComponents
import QtSelection.Geometry.Polygraph.SpecialArrangementPresentation

/-!
# Putting the special kernels in the original prefix coordinates
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix mem_labelPrefix)

/-- Place the distinguished label at its original index and preserve the
order of the other added labels. -/
def middlePrefixAddedEquiv {l : ℕ} (t : Fin (l + 1)) : Unit ⊕ Fin l ≃ Fin (l + 1) :=
  ((Equiv.sumComm Unit (Fin l)).trans (Equiv.optionEquivSumPUnit (Fin l)).symm).trans
    (finSuccEquiv' t).symm

@[simp]
theorem middlePrefixAddedEquiv_inl {l : ℕ} (t : Fin (l + 1)) :
    middlePrefixAddedEquiv t (.inl ()) = t := rfl

@[simp]
theorem middlePrefixAddedEquiv_inr {l : ℕ} (t : Fin (l + 1)) (j : Fin l) :
    middlePrefixAddedEquiv t (.inr j) = t.succAbove j := rfl

@[simp]
theorem middlePrefixAddedEquiv_symm_t {l : ℕ} (t : Fin (l + 1)) :
    (middlePrefixAddedEquiv t).symm t = .inl () :=
  (middlePrefixAddedEquiv t).symm_apply_eq.mpr (middlePrefixAddedEquiv_inl t).symm

@[simp]
theorem middlePrefixAddedEquiv_symm_succAbove {l : ℕ} (t : Fin (l + 1)) (j : Fin l) :
    (middlePrefixAddedEquiv t).symm (t.succAbove j) = .inr j :=
  (middlePrefixAddedEquiv t).symm_apply_eq.mpr (middlePrefixAddedEquiv_inr t j).symm

theorem map_deletedEarlierPrefix {l : ℕ} (t : Fin (l + 1)) :
    ((labelPrefix l t.val).map (Function.Embedding.inr : Fin l ↪ Unit ⊕ Fin l)).map
      (middlePrefixAddedEquiv t).toEmbedding = labelPrefix (l + 1) t.val := by
  ext j
  obtain ⟨j, rfl⟩ := (middlePrefixAddedEquiv t).surjective j
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  rcases j with x | j
  · cases x
    simp [Finset.mem_map, mem_labelPrefix]
  · simp only [middlePrefixAddedEquiv_inr, Finset.mem_map, Function.Embedding.inr_apply, Sum.inr.injEq,
      exists_eq_right]
    simpa only [deletedPrefixLength, lt_irrefl, ite_false] using mem_labelPrefix_deleted_iff t t.val j

section Cuts

variable (K : Type*) [Field K] (n l : ℕ) (t : Fin (l + 1))

local notation "ι" => Fin (n + 1)
local notation "κ'" => (Unit ⊕ Fin l)
local notation "κ" => Fin (l + 1)
local notation "base" => labelPrefix l t.val
local notation "earlier" => labelPrefix (l + 1) t.val
local notation "D" => CoordinateRing K ι (Fin l)
local notation "rot" => finRotate (n + 1)
local notation "addRelabel" => middlePrefixAddedEquiv t
local notation "E" => polygraphRelabelEquiv K κ' rot addRelabel
local notation "ins" => addedRelabelHom K ι (Sum.inr : Fin l → κ')
local notation "Zsmall" => middlePrefixSmallerSpecialIdeal K ι κ 0 earlier t
local notation "Zlarge" => middlePrefixLargerSpecialIdeal K ι κ earlier t
local notation "cut" o:max => assignmentFamilyCutIdeal K ι κ'
  (specialArrangementFamily ι (Fin l) o base) (Sum.inr (Sum.inl ()))

private theorem relabel_specialFamily_iff (original : Finset ι) (allowed : ι → Prop)
    (hAllowed : ∀ i, i ∈ original ↔ allowed (rot i)) (f : κ' → ι) :
    f ∈ specialArrangementFamily ι (Fin l) original base ↔
      rot ∘ f ∘ (addRelabel).symm ∈ freshAssignmentFamily ι κ allowed earlier t := by
  classical
  change (f (.inl ()) ∈ original ∧ f (.inl ()) ∉ (base).image (f ∘ Sum.inr)) ↔
    (allowed ((rot ∘ f ∘ (addRelabel).symm) t) ∧
      (rot ∘ f ∘ (addRelabel).symm) t ∉ (earlier).image (rot ∘ f ∘ (addRelabel).symm))
  have hImage : (earlier).image (rot ∘ f ∘ (addRelabel).symm) =
      ((base).image (f ∘ Sum.inr)).map (rot).toEmbedding := by
    rw [← map_deletedEarlierPrefix t]
    simp only [Finset.map_eq_image, Finset.image_image]
    congr 1
    funext j
    simp
  rw [hImage]
  simp only [Function.comp_apply, middlePrefixAddedEquiv_symm_t, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  exact and_congr_left' (hAllowed _)

private theorem map_specialCut_eq (original : Finset ι) (allowed : ι → Prop)
    (hAllowed : ∀ i, i ∈ original ↔ allowed (rot i)) :
    (cut original).map (E).toRingHom =
      assignmentFamilyCutIdeal K ι κ (freshAssignmentFamily ι κ allowed earlier t) (.inr t) := by
  have hF := relabel_specialFamily_iff n l t original allowed hAllowed
  simpa only [Sum.map_inr, middlePrefixAddedEquiv_inl] using
    map_assignmentFamilyCutIdeal_polygraphRelabelEquiv K rot addRelabel _ _ hF
      (.inr (.inl ()))

/-- Rotation and added-label restoration identify the full special cut. -/
theorem map_largeSpecialCut_middlePrefix :
    (cut (labelPrefix (n + 1) (n + 1))).map (E).toRingHom = Zlarge := by
  apply map_specialCut_eq K n l t _ (fun _ ↦ True)
  intro i
  exact iff_true_intro ((mem_labelPrefix (n + 1) i).mpr i.isLt)

/-- Rotation and added-label restoration identify the smaller special cut. -/
theorem map_smallSpecialCut_middlePrefix :
    (cut (labelPrefix (n + 1) n)).map (E).toRingHom = Zsmall := by
  apply map_specialCut_eq K n l t _ (fun i ↦ i ≠ 0)
  intro i
  have hFull : rot i ∈ labelPrefix (n + 1) (n + 1) := (mem_labelPrefix _ _).mpr (rot i).isLt
  simpa only [Nat.add_sub_cancel, hFull, true_and] using
    (mem_labelPrefix_finRotate_iff (le_refl (n + 1)) i)

/-- The ground inclusion followed by rotation and restoration is precisely
the opposite coordinate map used in the cyclic cut comparison. -/
theorem middlePrefixRelabel_ground (a : D) : E (ins a) = cyclicDeleteAlgHom K t a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := relations K ι (Fin l)) a
  rw [addedRelabelHom_mk, cyclicDeleteAlgHom_mk]
  rw [polygraphRelabelEquiv, AlgEquiv.trans_apply, originalRelabelEquiv_mk]
  change addedRelabelHom K ι addRelabel
    (Ideal.Quotient.mk (relations K ι κ') (originalAmbientRelabelEquiv K κ' rot
      (rename (addedRelabelVariable ι (Sum.inr : Fin l → κ')) p))) = _
  rw [addedRelabelHom_mk]
  have h : (rename (R := K) (addedRelabelVariable ι addRelabel)).comp
      ((originalAmbientRelabelEquiv K κ' rot).toAlgHom.comp
        (rename (addedRelabelVariable ι (Sum.inr : Fin l → κ')))) =
      rename (cyclicDeleteVariables (n := n) t) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i, b⟩ | ⟨j, b⟩) <;>
      simp [cyclicDeleteVariables, addedRelabelVariable, originalAmbientRelabelEquiv]
  exact congrArg (Ideal.Quotient.mk (relations K ι κ)) (DFunLike.congr_fun h p)

end Cuts

end QtSelection.Geometry.Polygraph
