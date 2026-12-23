import QtSelection.Geometry.Column.MonomialOrderedLocal
import QtSelection.Geometry.Punctual.OrderedAxisRegularity

/-!
# The labelled axis equations at a monomial point
-/

noncomputable section

open RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Punctual

universe u

variable (K : Type u) [Field K] (μ : YoungDiagram)

private abbrev index (_ : Type u) (ν : YoungDiagram) : FerrersIndex.{u} ν.card := diagramFerrersIndex ν

local notation "D" => index K μ
local notation "C'" => CoordinateRing K (ferrersWords D)
local notation "T" => reducedOrderedChartRing K D
local notation "A" => monomialChartLocalRing K μ
local notation "B" => monomialOrderedLocalRing K μ
local notation "F" => monomialIsospectralFiberRing K μ

/-- The local equations cutting out one axis of the ordered chart. -/
abbrev monomialOrderedLocalAxisEquation (axis : Bool) (i : Fin μ.card) : B :=
  monomialOrderedLocalCoordinate K μ (ULift.up i, axis)

local instance : Algebra A K := monomialChartLocalPointAlgebra K μ
local instance : Algebra T B := monomialOrderedLocalChartAlgebra K μ

variable [Algebra ℚ K]

/-- The monomial ordered point lies in both labelled axis cuts. -/
theorem orderedChartAxisIdeal_le_monomialOrderedLocalPrime (hμ : 0 < μ.card) (axis : Bool) :
    orderedChartAxisIdeal K D axis ≤ monomialOrderedLocalPrime K μ hμ := by
  let _ : IsLocalRing B := monomialOrderedLocalRing_isLocalRing K μ hμ
  let _ : IsLocalRing F := Character.monomialIsospectralFiberRing_isLocalRing K μ hμ
  let f : B →+* F := (monomialOrderedLocalFiberEquiv K μ).toRingHom.comp
    (Algebra.TensorProduct.includeRight : B →ₐ[A] K ⊗[A] B).toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change monomialOrderedLocalCoordinate K μ (i, axis) ∈ IsLocalRing.maximalIdeal B
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have he : f (monomialOrderedLocalCoordinate K μ (i, axis)) = monomialIsospectralFiberCoordinate K μ (i, axis) :=
    monomialOrderedLocalFiberEquiv_coordinate K μ (i, axis)
  exact (Character.monomialIsospectralFiberCoordinate_isNilpotent K μ hμ (i, axis)).not_isUnit
    (he ▸ hu.map f)

private theorem isRegular_of_map_algEquiv {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]
    [Algebra R S] [Algebra R U] (e : S ≃ₐ[R] U) (l : List R)
    (h : IsRegular U (l.map (algebraMap R U))) : IsRegular S (l.map (algebraMap R S)) := by
  have hm : (l.map (algebraMap R S)).map e = l.map (algebraMap R U) := by
    rw [List.map_map]
    exact congrArg (fun f : R → U ↦ l.map f) (funext e.commutes)
  suffices hf : List.Forall₂ (fun (x : S) (y : U) ↦ ∀ z, e.toAddEquiv (x • z) = y • e.toAddEquiv z)
      (l.map (algebraMap R S)) ((l.map (algebraMap R S)).map e) by
    exact e.toAddEquiv.isRegular_congr hf |>.mpr (hm.symm ▸ h)
  exact List.forall₂_map_right_iff.mpr <| List.forall₂_same.mpr fun x _ z ↦ e.map_mul x z

/-- Under chart flatness the local axis coordinates are a regular sequence. -/
theorem monomialOrderedLocalAxisEquation_isRegular_of_flat [Module.Flat C' T]
    (hμ : 0 < μ.card) (axis : Bool) :
    IsRegular B (List.ofFn (monomialOrderedLocalAxisEquation K μ axis)) := by
  let P := monomialOrderedLocalPrime K μ hμ
  let U := Localization.AtPrime P
  let e : B ≃ₐ[T] U := monomialOrderedLocalRingEquivAtPrime K μ hμ
  let l := List.ofFn (orderedChartAxisEquation K D axis)
  have hP := orderedChartAxisIdeal_le_monomialOrderedLocalPrime K μ hμ axis
  have hReg : IsRegular U (l.map (algebraMap T U)) :=
    orderedChartAxisEquation_isRegular_atPrime_of_flat K D hμ axis P hP
  have hh : IsRegular B (l.map (algebraMap T B)) := isRegular_of_map_algEquiv e l hReg
  rw [List.map_ofFn] at hh
  exact hh

end QtSelection.Geometry.MonomialChart.Atlas
