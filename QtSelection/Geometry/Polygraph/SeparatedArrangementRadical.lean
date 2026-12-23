import QtSelection.Geometry.Polygraph.OrderedHorizontalCuts
import QtSelection.Geometry.Polygraph.SeparatedBaseChange
import QtSelection.Geometry.Polygraph.SectionSeparators
import Mathlib.RingTheory.Flat.Localization

/-!
# Reducedness after adding an extra horizontal equation on the separated locus
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*)
set_option quotPrecheck false
set_option hygiene false
local notation "B" => OrderedRing K ι
local notation "A" => CoordinateRing K ι κ
local notation "U" => B' ⊗[B] A
local notation "J" => arrangementIdeal K ι κ 1 (Singleton.singleton original : Finset ι) added
set_option hygiene true

variable (B' : Type*) [CommRing B'] [Algebra (OrderedRing K ι) B']

variable [Fintype ι] [Fintype κ] [DecidableEq ι]

variable (hDistinct : ∀ ⦃i j : ι⦄, i ≠ j →
  IsUnit (algebraMap (OrderedRing K ι) B' (X (i, true) - X (j, true))))

variable (original : ι) (added : Finset κ)

omit [Fintype ι] [Fintype κ] in
/-- Restricting the arrangement with one available original label amounts to
cutting that coordinate in the sections whose designated additions avoid it. -/
theorem mem_singleOriginal_arrangement_iff (a : A) :
    a ∈ J ↔ ∀ f : κ → ι, original ∉ added.image f →
      restrict K ι κ f a ∈ orderedHorizontalIdeal K ι {original} := by
  rw [mem_arrangementIdeal_iff]
  constructor
  · intro h f hf
    let s : ArrangementSection ι κ 1 {original} added := ⟨(f, {original}), by simp [hf]⟩
    rw [← ker_eraseHorizontal]
    exact h s
  · intro h s
    have hT : s.val.2 = {original} :=
      Finset.eq_of_subset_of_card_le s.property.1 (by simpa using s.property.2.2)
    have hf : original ∉ added.image s.val.1 := fun hm ↦
      Finset.disjoint_left.mp s.property.2.1 (hT.symm ▸ Finset.mem_singleton_self original) hm
    change eraseHorizontal K ι s.val.2 (restrict K ι κ s.val.1 a) = 0
    rw [hT]
    have hmem := h s.val.1 hf
    rwa [← ker_eraseHorizontal] at hmem

variable (denominators : Submonoid (OrderedRing K ι)) [hLocalization : IsLocalization denominators B']

local instance separatedTensorCommRing : CommRing U := Algebra.TensorProduct.instCommRing

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
/-- The polygraph coordinate map induced by extending the ordered-coordinate algebra. -/
def polygraphToOrderedBaseChange : A →ₐ[B] U := Algebra.TensorProduct.includeRight

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
@[simp]
theorem polygraphToOrderedBaseChange_apply (a : A) :
    polygraphToOrderedBaseChange K ι κ B' a = (1 : B') ⊗ₜ[B] a := rfl

end QtSelection.Geometry.Polygraph
