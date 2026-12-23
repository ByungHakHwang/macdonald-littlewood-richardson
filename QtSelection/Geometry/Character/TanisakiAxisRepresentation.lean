import QtSelection.Geometry.Column.TanisakiGrading
import QtSelection.Geometry.Column.TanisakiFinite
import Mathlib.RepresentationTheory.FinGroupCharZero

/-!
# Equivariant quotient and graded inclusion on the monomial fibre axis

The Tanisaki surjection and the inclusions of the vertical degree pieces
are morphisms of finite-dimensional label representations.
-/

universe u

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Column

set_option quotPrecheck false
set_option hygiene false
local notation "F" => monomialFiberHorizontalZero K μ
set_option hygiene true

variable {K G : Type u} [Field K] [Monoid G]

private abbrev fdRepToRep := forget₂ (FDRep K G) (Rep K G)

private def repMapOfEquivariant {V W : FDRep K G} (f : V →ₗ[K] W)
    (hf : ∀ g, f.comp (V.ρ g) = (W.ρ g).comp f) :
    (fdRepToRep (K := K) (G := G)).obj V ⟶ (fdRepToRep (K := K) (G := G)).obj W :=
  Rep.ofHom ⟨f, fun g ↦ by
    change f.comp (V.ρ g) = (W.ρ g).comp f
    exact hf g⟩

private def fdRepMapOfEquivariant {V W : FDRep K G} (f : V →ₗ[K] W)
    (hf : ∀ g, f.comp (V.ρ g) = (W.ρ g).comp f) : V ⟶ W :=
  fdRepToRep.preimage (repMapOfEquivariant f hf)

private theorem fdRepMapOfEquivariant_epi {V W : FDRep K G} (f : V →ₗ[K] W)
    (hf : ∀ g, f.comp (V.ρ g) = (W.ρ g).comp f) (h : Function.Surjective f) :
    Epi (fdRepMapOfEquivariant f hf) := by
  apply fdRepToRep.epi_of_epi_map
  rw [fdRepMapOfEquivariant, Functor.map_preimage]
  exact (Rep.epi_iff_surjective _).mpr h

private theorem fdRepMapOfEquivariant_mono {V W : FDRep K G} (f : V →ₗ[K] W)
    (hf : ∀ g, f.comp (V.ρ g) = (W.ρ g).comp f) (h : Function.Injective f) :
    Mono (fdRepMapOfEquivariant f hf) := by
  apply fdRepToRep.mono_of_mono_map
  rw [fdRepMapOfEquivariant, Functor.map_preimage]
  exact (Rep.mono_iff_injective _).mpr h

variable (K : Type u) [Field K] (μ : YoungDiagram)

private abbrev axisLabel := OrderedLabel.{u} μ.card
local notation "Labels" => axisLabel μ
local notation "LabelGroup" => Equiv.Perm Labels

/-- The Tanisaki quotient as a finite-dimensional permutation representation. -/
def tanisakiQuotientFDRep : FDRep K LabelGroup :=
  FDRep.of (tanisakiQuotientLabelRepresentation K μ)

/-- The horizontal-zero fibre as a finite-dimensional permutation representation. -/
def monomialFiberHorizontalZeroFDRep (hPos : 0 < μ.card) : FDRep K LabelGroup := by
  let _ : Module.Finite K F := monomialFiberHorizontalZero_finite K μ hPos
  exact FDRep.of (monomialFiberHorizontalZeroLabelRepresentation K μ)

/-- Relabelling on the pure vertical degree piece. -/
def monomialFiberHorizontalZeroPieceRepresentation (d : ℕ) :
    Representation K LabelGroup (monomialFiberHorizontalZeroPiece K μ (0, d)) :=
  (monomialFiberHorizontalZeroLabelRepresentation K μ).subrepresentation
    (monomialFiberHorizontalZeroPiece K μ (0, d)) (fun σ p hp ↦
      (monomialFiberHorizontalZeroPieceRelabel K μ σ d ⟨p, hp⟩).property)

/-- The pure vertical degree piece as a finite-dimensional representation. -/
def monomialFiberHorizontalZeroPieceFDRep (hPos : 0 < μ.card) (d : ℕ) : FDRep K LabelGroup := by
  let _ : Module.Finite K F := monomialFiberHorizontalZero_finite K μ hPos
  exact FDRep.of (monomialFiberHorizontalZeroPieceRepresentation K μ d)

/-- The surjection from the Tanisaki quotient is a morphism of label representations. -/
def tanisakiToHorizontalZeroFDRep (hPos : 0 < μ.card) (hRel : TanisakiRelationsHold K μ) :
    tanisakiQuotientFDRep K μ ⟶ monomialFiberHorizontalZeroFDRep K μ hPos :=
  fdRepMapOfEquivariant (tanisakiQuotientToHorizontalZeroFiber K μ hRel).toLinearMap
    (fun σ ↦ congrArg AlgHom.toLinearMap
      (tanisakiQuotientToHorizontalZeroFiber_comp_relabel K μ hRel σ))

instance tanisakiToHorizontalZeroFDRep_epi (hPos : 0 < μ.card) (hRel : TanisakiRelationsHold K μ) :
    Epi (tanisakiToHorizontalZeroFDRep K μ hPos hRel) :=
  fdRepMapOfEquivariant_epi _ _ (tanisakiQuotientToHorizontalZeroFiber_surjective K μ hRel)

/-- The vertical degree piece includes equivariantly in the horizontal-zero fibre. -/
def horizontalZeroPieceToFDRep (hPos : 0 < μ.card) (d : ℕ) :
    monomialFiberHorizontalZeroPieceFDRep K μ hPos d ⟶ monomialFiberHorizontalZeroFDRep K μ hPos :=
  fdRepMapOfEquivariant (monomialFiberHorizontalZeroPiece K μ (0, d)).subtype (fun _ ↦ rfl)

instance horizontalZeroPieceToFDRep_mono (hPos : 0 < μ.card) (d : ℕ) :
    Mono (horizontalZeroPieceToFDRep K μ hPos d) :=
  fdRepMapOfEquivariant_mono _ _ Subtype.val_injective

end QtSelection.Geometry.Character
