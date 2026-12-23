import QtSelection.Geometry.Column.TanisakiAxisTranspose
import QtSelection.Geometry.Character.TanisakiAxisTorusTrace

/-!
# Transport the zero-axis actions by transposition

Swapping the coordinate axes conjugates the weighted label action on
the horizontal-zero quotient to that on the vertical-zero quotient.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "F" => monomialIsospectralFiberRing K μ
local notation "V" => monomialFiberVerticalZero K μ
local notation "E" => monomialFiberHorizontalToVerticalZeroTransposeEquiv K μ
local notation "φ" => monomialIsospectralFiberTransposeEquiv K μ
local notation "e" => diagramTransposeLabelEquiv K μ

/-- The torus scaling on the vertical-zero quotient. -/
def monomialFiberVerticalZeroScale (a b : Kˣ) : V →ₐ[K] V :=
  (E).toAlgHom.comp ((monomialFiberHorizontalZeroScale K μ.transpose b a).comp (E).symm.toAlgHom)

/-- The label permutation action on the vertical-zero quotient. -/
def monomialFiberVerticalZeroRelabel (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) : V →ₐ[K] V :=
  (E).toAlgHom.comp
    ((monomialFiberHorizontalZeroRelabel K μ.transpose ((e).symm.permCongr σ)).comp (E).symm.toAlgHom)

theorem monomialFiberVerticalZeroScale_mk (a b : Kˣ) (x : F) :
    monomialFiberVerticalZeroScale K μ a b (Ideal.Quotient.mk (monomialFiberVerticalIdeal K μ) x) =
      Ideal.Quotient.mk (monomialFiberVerticalIdeal K μ) (monomialIsospectralFiberScale K μ a b x) := by
  obtain ⟨y, rfl⟩ := (φ).surjective x
  change E (monomialFiberHorizontalZeroScale K μ.transpose b a
      ((E).symm (Ideal.Quotient.mk (monomialFiberVerticalIdeal K μ) (φ y)))) = _
  rw [← monomialFiberHorizontalToVerticalZeroTransposeEquiv_mk K μ y, AlgEquiv.symm_apply_apply,
    monomialFiberHorizontalZeroScale_mk, monomialFiberHorizontalToVerticalZeroTransposeEquiv_mk,
    monomialIsospectralFiberTransposeEquiv_scale]

theorem monomialFiberVerticalZeroRelabel_mk_of_pos (hPos : 0 < μ.card)
    (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) (x : F) :
    monomialFiberVerticalZeroRelabel K μ σ (Ideal.Quotient.mk (monomialFiberVerticalIdeal K μ) x) =
      Ideal.Quotient.mk (monomialFiberVerticalIdeal K μ)
        (monomialIsospectralFiberLabelRepresentation K μ hPos σ x) := by
  obtain ⟨y, rfl⟩ := (φ).surjective x
  have hPosT : 0 < μ.transpose.card := by rwa [YoungDiagram.card_transpose]
  change E (monomialFiberHorizontalZeroRelabel K μ.transpose ((e).symm.permCongr σ)
      ((E).symm (Ideal.Quotient.mk (monomialFiberVerticalIdeal K μ) (φ y)))) = _
  rw [← monomialFiberHorizontalToVerticalZeroTransposeEquiv_mk K μ y, AlgEquiv.symm_apply_apply,
    monomialFiberHorizontalZeroRelabel_mk_of_pos K μ.transpose hPosT,
    monomialFiberHorizontalToVerticalZeroTransposeEquiv_mk,
    monomialIsospectralFiberTransposeEquiv_relabel K μ hPos hPosT]

theorem trace_monomialFiberVerticalZeroScale_mul_relabel_eq_transpose
    (a b : Kˣ) (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) :
    LinearMap.trace K V ((monomialFiberVerticalZeroScale K μ a b).toLinearMap *
        (monomialFiberVerticalZeroRelabel K μ σ).toLinearMap) =
      LinearMap.trace K (monomialFiberHorizontalZero K μ.transpose)
        ((monomialFiberHorizontalZeroScale K μ.transpose b a).toLinearMap *
          monomialFiberHorizontalZeroLabelRepresentation K μ.transpose ((e).symm.permCongr σ)) := by
  let f := (monomialFiberHorizontalZeroScale K μ.transpose b a).toLinearMap *
    monomialFiberHorizontalZeroLabelRepresentation K μ.transpose ((e).symm.permCongr σ)
  let g := (monomialFiberVerticalZeroScale K μ a b).toLinearMap *
    (monomialFiberVerticalZeroRelabel K μ σ).toLinearMap
  have he : (E).toLinearEquiv.conj f = g := by
    apply LinearMap.ext
    intro x
    let y := (E).symm x
    let t := monomialFiberHorizontalZeroRelabel K μ.transpose ((e).symm.permCongr σ) y
    let s := monomialFiberHorizontalZeroScale K μ.transpose b a
    change E (s t) = E (s ((E).symm (E t)))
    rw [AlgEquiv.symm_apply_apply]
  change LinearMap.trace K V g = _
  rw [← he, LinearMap.trace_conj']

end QtSelection.Geometry.Column
