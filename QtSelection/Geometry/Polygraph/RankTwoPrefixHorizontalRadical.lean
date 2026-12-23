import QtSelection.Geometry.Polygraph.RankTwoAddedCoordinateRadical
import QtSelection.Geometry.Polygraph.RankTwoArrangementGenerators
import QtSelection.Geometry.Polygraph.AddedTypeRelabel

/-!
# A distinguished added coordinate after previously fixing its prefix

The first original horizontal coordinate and one free added horizontal coordinate
give a reduced cut even after an arbitrary group of other added labels is fixed.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

variable (K : Type*) [Field K] (κ₀ κ₁ : Type*)

local notation "ι" => Fin 2
local notation "κ" => Unit ⊕ κ₁
local notation "κ'" => κ₀ ⊕ κ
local notation "A" => CoordinateRing K ι κ'
local notation "B" => CoordinateRing K ι κ
local notation "q" => Ideal.Quotient.mk (relations K ι κ')
local notation "qB" => Ideal.Quotient.mk (relations K ι κ)
local notation "F" => fixAddedLabels K ι κ₀ κ (fun _ ↦ 1)
local notation "J" => fixedAddedLabelIdeal K ι κ₀ κ (fun _ ↦ 1)

private theorem fixedPrefix_map_twoHorizontal :
    (Ideal.span ({q (x K κ' 0), q (a K (Sum.inr (.inl ())))} : Set A)).map (F).toRingHom =
      Ideal.span ({qB (x K κ 0), qB (a K (Sum.inl ()))} : Set B) := by
  rw [Ideal.map_span]
  congr 1
  ext p
  simp [Set.image_insert_eq, fixAddedLabels_mk, fixedAddedSubstitution]

/-- The cut by the first original and a single free added horizontal coordinate
is radical after a group of added labels is fixed at the second original label. -/
theorem fixedPrefixHorizontalIdeal_isRadical :
    (J ⊔ Ideal.span ({q (x K κ' 0), q (a K (Sum.inr (.inl ())))} : Set A)).IsRadical := by
  have hf : Function.Surjective (F).toRingHom :=
    (fixAddedLabels_leftInverse K ι κ₀ κ (fun _ ↦ 1)).surjective
  have hker : Ideal.comap (F).toRingHom ⊥ = J := by
    rw [← RingHom.ker_eq_comap_bot, fixAddedLabels_ker]
  rw [sup_comm, ← hker, ← Ideal.comap_map_of_surjective _ hf, fixedPrefix_map_twoHorizontal]
  exact (distinguishedHorizontalIdeal_isRadical K κ₁).comap _

end QtSelection.Geometry.Polygraph.RankTwo
