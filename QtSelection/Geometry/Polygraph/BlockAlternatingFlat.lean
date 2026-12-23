import QtSelection.Geometry.Polygraph.BlockAlternatingIdeal

/-!
# Flatness of alternating ideal powers over the vertical variables
-/

noncomputable section

open MvPolynomial

universe u

namespace QtSelection.Geometry.Polygraph

open QtSelection.Geometry.MonomialChart.Atlas

variable (K : Type u) [Field K] (n d : ℕ)

private abbrev blockOrderedLabel (_ : Type u) (n : ℕ) := OrderedLabel.{u} n

local notation "L" => blockOrderedLabel K n
local notation "B" => OrderedRing K L
local notation "A" => CoordinateRing K L (Fin d × L)
local notation "V" => VerticalRing K L
local notation "J" => orderedAlternatingIdeal K n

/-- The vertical variables in the full ordered coordinate ring. -/
abbrev verticalAlgebraOfOrderedLabels : Algebra V B :=
  (rename (R := K) (fun i : L ↦ (i, true))).toRingHom.toAlgebra

attribute [local instance] verticalAlgebraOfOrderedLabels

private def identityBlockRestrictionVertical : A →ₗ[V] B where
  __ := (identityBlockRestriction K L (Fin d)).toAddMonoidHom
  map_smul' c a := by
    change identityBlockRestriction K L (Fin d) (c • a) = c • identityBlockRestriction K L (Fin d) a
    simp only [Algebra.smul_def, map_mul]
    have hc := DFunLike.congr_fun (restrict_originalCoordinates K L (Fin d × L) Prod.snd)
      (rename (fun i : L ↦ (i, true)) c)
    change restrict K L (Fin d × L) Prod.snd
        (originalCoordinates K L (Fin d × L) (rename (fun i : L ↦ (i, true)) c)) =
      rename (fun i : L ↦ (i, true)) c at hc
    exact congrArg (· * identityBlockRestriction K L (Fin d) a) hc

variable [CharZero K]

/-- The alternating ideal power is linearly equivalent to the range of the
actual block sign projection on the polygraph. -/
def blockAlternatingProjectorRangeEquiv :
    LinearMap.range (blockAlternatingProjector K L (Fin d)) ≃ₗ[V] ↥(J ^ d : Ideal B) := by
  let W := LinearMap.range (blockAlternatingProjector K L (Fin d))
  let h (a : W) : IsBlockAlternating K L (Fin d) a.val := by
    obtain ⟨v, hv⟩ := a.property
    rw [← hv]
    exact blockAlternatingProjector_image K L (Fin d) v
  let g : W →ₗ[V] ↥(J ^ d : Ideal B) :=
    LinearMap.codRestrict ((J ^ d : Ideal B).restrictScalars V)
      ((identityBlockRestrictionVertical K n d).comp W.subtype) fun a ↦ by
        rw [← blockAlternatingImage_eq_orderedAlternatingIdeal_pow K n d]
        exact ⟨a.val, h a, rfl⟩
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    apply identityBlockRestriction_injOn_blockAlternating K L (Fin d) (h a) (h b)
    exact congrArg Subtype.val hab
  · intro p
    have hp : p.val ∈ blockAlternatingImage K n d := by
      rw [blockAlternatingImage_eq_orderedAlternatingIdeal_pow]
      exact p.property
    obtain ⟨a, ha, hea⟩ := hp
    refine ⟨⟨a, ⟨a, blockAlternatingProjector_fixed K L (Fin d) ha⟩⟩, ?_⟩
    exact Subtype.ext hea

/-- Flatness of the relevant actual polygraph implies flatness of the power
of the alternating ideal. -/
theorem orderedAlternatingIdeal_pow_flat_of_polygraph [Module.Flat V A] :
    Module.Flat V ↥(J ^ d : Ideal B) := by
  let q := blockAlternatingProjector K L (Fin d)
  let W := LinearMap.range q
  have h : q.rangeRestrict.comp W.subtype = LinearMap.id := by
    ext a
    change q a.val = a.val
    have ha : IsBlockAlternating K L (Fin d) a.val := by
      obtain ⟨v, hv⟩ := a.property
      rw [← hv]
      exact blockAlternatingProjector_image K L (Fin d) v
    exact blockAlternatingProjector_fixed K L (Fin d) ha
  let : Module.Flat V W := Module.Flat.of_retract W.subtype q.rangeRestrict h
  exact Module.Flat.of_linearEquiv (blockAlternatingProjectorRangeEquiv K n d).symm

end QtSelection.Geometry.Polygraph
