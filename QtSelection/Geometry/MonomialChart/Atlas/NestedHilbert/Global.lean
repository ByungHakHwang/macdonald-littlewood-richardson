import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AffinePoints
import QtSelection.Geometry.AffineFamily.ContainmentIdeal
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# The closed nested Hilbert incidence

The two families over every affine open of the relative Hilbert product define
the ideal of containment. Its base-change identity glues these equations.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] (n m : ℕ)

local notation "H" => nestedHilbertAmbient S n m

/-- The ideal sheaf cutting out containment of the second ideal in the first. -/
def nestedHilbertIdeal : (H).IdealSheafData where
  ideal U :=
    (nestedHilbertFirstFamily S n m U.2.fromSpec).containmentIdeal
      (nestedHilbertSecondFamily S n m U.2.fromSpec)
  map_ideal_basicOpen U f := by
    let V := (H).affineBasicOpen f
    let i : op U.1 ⟶ op V.1 := (homOfLE ((H).basicOpen_le f)).op
    let g := (H).presheaf.map i
    have he : Spec.map (CommRingCat.ofHom g.hom) ≫ U.2.fromSpec = V.2.fromSpec :=
      U.2.map_fromSpec V.2 i
    change
      ((nestedHilbertFirstFamily S n m U.2.fromSpec).containmentIdeal
        (nestedHilbertSecondFamily S n m U.2.fromSpec)).map g.hom =
      (nestedHilbertFirstFamily S n m V.2.fromSpec).containmentIdeal
        (nestedHilbertSecondFamily S n m V.2.fromSpec)
    rw [← he, nestedHilbertFirstFamily_baseChange, nestedHilbertSecondFamily_baseChange,
      AffineFamily.containmentIdeal_baseChange]

/-- The scheme of pairs of plane subschemes with the first contained in the second. -/
def nestedHilbertScheme : Scheme.{u} :=
  (nestedHilbertIdeal S n m).subscheme

/-- The closed immersion of the nested Hilbert scheme into the relative product. -/
def nestedHilbertInclusion : nestedHilbertScheme S n m ⟶ H :=
  (nestedHilbertIdeal S n m).subschemeι

instance : IsClosedImmersion (nestedHilbertInclusion S n m) :=
  inferInstanceAs (IsClosedImmersion (nestedHilbertIdeal S n m).subschemeι)

@[simp]
theorem nestedHilbertInclusion_ker :
    (nestedHilbertInclusion S n m).ker = nestedHilbertIdeal S n m :=
  (nestedHilbertIdeal S n m).ker_subschemeι

/-- The equations on an affine open are precisely family containment after any ring map. -/
theorem nestedHilbertIdeal_le_ker_affineOpenMap_iff
    (U : (H).affineOpens) {R : Type u} [CommRing R] (g : Γ(H, U.1) →+* R) :
    (nestedHilbertIdeal S n m).ideal U ≤ RingHom.ker g ↔
      (nestedHilbertSecondFamily S n m (Spec.map (CommRingCat.ofHom g) ≫ U.2.fromSpec)).ideal ≤
        (nestedHilbertFirstFamily S n m (Spec.map (CommRingCat.ofHom g) ≫ U.2.fromSpec)).ideal := by
  rw [nestedHilbertFirstFamily_baseChange, nestedHilbertSecondFamily_baseChange]
  exact AffineFamily.containmentIdeal_le_ker_iff _ _ g

end QtSelection.Geometry.MonomialChart.Atlas
