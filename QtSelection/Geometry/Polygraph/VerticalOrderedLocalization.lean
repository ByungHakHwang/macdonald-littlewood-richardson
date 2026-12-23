import QtSelection.Geometry.Polygraph.CoordinateAxes
import QtSelection.Geometry.Polygraph.LocalizedAssignmentFamilies

/-!
# Vertical and ordered localization of polygraphs

The denominators of a vertical open can be inverted before or after
passing from the ordered coordinate ring to the polygraph.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

section BaseChange

variable (R : Type*) [CommRing R] (ι κ : Type*)

local notation "V" => VerticalRing R ι
local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ

/-- Regard a denominator in the vertical polynomial ring as an ordered-coordinate denominator. -/
def orderedVerticalSubmonoid (D : Submonoid V) : Submonoid B :=
  D.map (rename (R := R) (fun i : ι ↦ (i, true))).toRingHom.toMonoidHom

theorem orderedVerticalSubmonoid_map (D : Submonoid V) :
    Algebra.algebraMapSubmonoid A (orderedVerticalSubmonoid R ι D) =
      Algebra.algebraMapSubmonoid A D := by
  change (D.map (rename (R := R) (fun i : ι ↦ (i, true))).toRingHom.toMonoidHom).map
      (algebraMap B A).toMonoidHom = D.map (algebraMap V A).toMonoidHom
  rw [Submonoid.map_map]
  rfl

set_option quotPrecheck false
set_option hygiene false
local notation "U" => S ⊗[B] A
local notation "T" => Localization D ⊗[V] A
local notation "L" => Localization (Algebra.algebraMapSubmonoid A D)
set_option hygiene true

variable (S : Type*) [CommRing S] [Algebra (OrderedRing R ι) S] (D : Submonoid (VerticalRing R ι))
variable [IsLocalization (orderedVerticalSubmonoid R ι D) S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local instance orderedLocalizationTensorCommRing : CommRing U := Algebra.TensorProduct.instCommRing

local instance verticalLocalizationTensorCommRing : CommRing T := Algebra.TensorProduct.instCommRing

/-- Ordered coefficient extension across a vertical open is the same localization
of the polygraph coordinate ring as direct inversion of the vertical denominators. -/
def orderedVerticalLocalizationEquiv : U ≃ₐ[A] L := by
  let h := IsLocalization.tensorRight (S := A) S (orderedVerticalSubmonoid R ι D)
  let : IsLocalization (Algebra.algebraMapSubmonoid A D) U :=
    orderedVerticalSubmonoid_map R ι κ D ▸ h
  exact IsLocalization.algEquiv (Algebra.algebraMapSubmonoid A D) U L

/-- The comparison with the scalar extension over the vertical coordinate ring. -/
def orderedVerticalBaseChangeEquiv : U ≃ₐ[A] T := by
  let : IsLocalization (Algebra.algebraMapSubmonoid A D) T := IsLocalization.tensorRight (Localization D) D
  exact (orderedVerticalLocalizationEquiv R ι κ S D).trans
    (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid A D) L T)

@[simp]
theorem orderedVerticalLocalizationEquiv_apply_one_tmul (a : A) :
    orderedVerticalLocalizationEquiv R ι κ S D (1 ⊗ₜ[B] a) = algebraMap A L a :=
  (orderedVerticalLocalizationEquiv R ι κ S D).commutes a

@[simp]
theorem orderedVerticalBaseChangeEquiv_apply_one_tmul (a : A) :
    orderedVerticalBaseChangeEquiv R ι κ S D (1 ⊗ₜ[B] a) = 1 ⊗ₜ[V] a :=
  (orderedVerticalBaseChangeEquiv R ι κ S D).commutes a

/-- Extension of a polygraph ideal commutes with the comparison to the direct localization. -/
@[simp]
theorem orderedVerticalLocalizationEquiv_map_ideal (I : Ideal A) :
    (I.map (familyTensorInclude R ι κ S)).map
      (orderedVerticalLocalizationEquiv R ι κ S D).toRingHom = I.map (algebraMap A L) := by
  rw [Ideal.map_map]
  exact congrArg (fun f : A →+* L ↦ I.map f) <| RingHom.ext fun a ↦
    orderedVerticalLocalizationEquiv_apply_one_tmul R ι κ S D a

/-- Extension of a polygraph ideal commutes with the comparison to vertical scalar extension. -/
@[simp]
theorem orderedVerticalBaseChangeEquiv_map_ideal (I : Ideal A) :
    (I.map (familyTensorInclude R ι κ S)).map
      (orderedVerticalBaseChangeEquiv R ι κ S D).toRingHom = I.map (algebraMap A T) := by
  rw [Ideal.map_map]
  exact congrArg (fun f : A →+* T ↦ I.map f) <| RingHom.ext fun a ↦
    orderedVerticalBaseChangeEquiv_apply_one_tmul R ι κ S D a

end BaseChange

end QtSelection.Geometry.Polygraph
