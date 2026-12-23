import QtSelection.Geometry.Polygraph.FinalHomogeneousBasis
import QtSelection.Geometry.Polygraph.IsospectralAxisFromFlat

/-!
# Ordered chart flatness from the common polygraph bases

The common basis uses finite ordinals, whereas block alternation uses
ordered point labels and one copy of those labels per alternating block.
Transporting a basis across these label equivalences supplies the
polygraph flatness hypotheses of the chart theorem.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

universe u

section Relabel

variable (K : Type*) [Field K] {ι ι' κ κ' : Type*} (e : ι ≃ ι') (f : κ ≃ κ')

local notation "V" => VerticalRing K ι
local notation "V'" => VerticalRing K ι'
local notation "A" => CoordinateRing K ι κ
local notation "A'" => CoordinateRing K ι' κ'
local notation "eV" => verticalRelabelEquiv K e

local instance : RingHomInvPair (eV).toRingHom (eV).symm.toRingHom := RingHomInvPair.of_ringEquiv eV
local instance : RingHomInvPair (eV).symm.toRingHom (eV).toRingHom := RingHomInvPair.of_ringEquiv (eV).symm

/-- Relabel both defining coordinate lists, using the induced relabelling
of the vertical scalar ring. -/
def polygraphRelabelVerticalLinearEquiv : A ≃ₛₗ[(eV).toRingHom] A' where
  toAddEquiv := (polygraphRelabelEquiv K κ e f).toAddEquiv
  map_smul' v a := by
    change polygraphRelabelEquiv K κ e f (verticalCoordinates K ι κ v * a) =
      verticalCoordinates K ι' κ' (eV v) * polygraphRelabelEquiv K κ e f a
    rw [map_mul]
    congr 1
    rw [polygraphRelabelEquiv, AlgEquiv.trans_apply]
    change addedRelabelEquiv K ι' f
        (originalRelabelEquiv K κ e (originalCoordinates K ι κ (rename (fun i : ι ↦ (i, true)) v))) =
      originalCoordinates K ι' κ' (rename (fun i : ι' ↦ (i, true)) (rename e v))
    rw [originalRelabelEquiv_originalCoordinates, addedRelabelEquiv_originalCoordinates]
    change originalCoordinates K ι' κ'
      (rename (e.prodCongr (Equiv.refl Bool)) (rename (fun i : ι ↦ (i, true)) v)) = _
    rw [rename_rename, rename_rename]
    rfl

/-- A vertical basis survives arbitrary bijections of both lists. -/
def polygraphBasisRelabel {β : Type*} (B : Module.Basis β V A) : Module.Basis β V' A' :=
  QtSelection.Algebra.transportBasis eV (polygraphRelabelVerticalLinearEquiv K e f) B

end Relabel

open QtSelection.Geometry.MonomialChart.Atlas

section OrderedCharts

variable (K : Type u) [Field K] (n : ℕ)

private abbrev polygraphOrderedLabel (_ : Type u) (m : ℕ) := OrderedLabel.{u} m

local notation "L" => polygraphOrderedLabel K (n + 1)

/-- The finite-ordinal common basis provides freeness for the labels in
the actual block-alternation construction. -/
theorem blockPolygraphFree_of_commonBasis (d : ℕ)
    (h : HasHomogeneousPrefixBasis K n (d * (n + 1))) :
    Module.Free (VerticalRing K L) (CoordinateRing K L (Fin d × L)) := by
  obtain ⟨β, B, _, _, _⟩ := h
  let e : Fin (n + 1) ≃ L := Equiv.ulift.symm
  let f : Fin (d * (n + 1)) ≃ Fin d × L := finProdFinEquiv.symm.trans ((Equiv.refl (Fin d)).prodCongr e)
  exact Module.Free.of_basis (polygraphBasisRelabel K e f B)

variable [CharZero K] [Algebra ℚ K] [IsAlgClosed K]

attribute [local instance] reducedOrderedChartVerticalAlgebra

/-- Homogeneous common bases for the block sizes give vertical flatness
of every Ferrers chart for the same number of original points. -/
theorem reducedOrderedChart_flat_vertical_of_commonBases
    (D : FerrersIndex.{u} (n + 1)) (h : ∀ d, HasHomogeneousPrefixBasis K n (d * (n + 1))) :
    Module.Flat (MvPolynomial (Fin (n + 1)) K) (reducedOrderedChartRing K D) := by
  apply reducedOrderedChart_flat_vertical_of_polygraphs K (n + 1) D
    (Nat.succ_pos n)
  intro d
  let : Module.Free (VerticalRing K L) (CoordinateRing K L (Fin d × L)) :=
    blockPolygraphFree_of_commonBasis K n d (h d)
  infer_instance

end OrderedCharts

end QtSelection.Geometry.Polygraph
