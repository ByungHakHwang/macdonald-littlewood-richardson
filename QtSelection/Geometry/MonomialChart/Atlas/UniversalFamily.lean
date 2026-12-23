import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AffinePoints
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# The universal embedded finite family over the plane Hilbert scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
open TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar Plane)

universe u

variable {A R T : Type u} [CommRing A] [CommRing R] [CommRing T]

private def affinePointHom (f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A)) :
    CommRingCat.of A ⟶ CommRingCat.of R :=
  (Scheme.ΓSpecIso _).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso _).hom

private theorem affinePointHom_specMap (f : CommRingCat.of A ⟶ CommRingCat.of R) :
    affinePointHom (Spec.map f) = f := by
  simp [affinePointHom, Scheme.ΓSpecIso_naturality]

private theorem affinePointHom_comp (f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A))
    (g : R →+* T) :
    affinePointHom (Spec.map (CommRingCat.ofHom g) ≫ f) =
      affinePointHom f ≫ CommRingCat.ofHom g := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective f
  rw [← Spec.map_comp, affinePointHom_specMap, affinePointHom_specMap]

private theorem eval_map_natural (g : R →+* T) (c : PlaneVar → R) :
    (MvPolynomial.eval (g ∘ c)).comp (MvPolynomial.map g) = g.comp (MvPolynomial.eval c) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro v
    simp

variable (S : Type u) [CommRing S] {X : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of S))

/-- The affine plane over a scheme lying over the chosen affine base. -/
abbrev hilbertPlaneOver : Scheme.{u} :=
  pullback a (Spec.algebraMap S (Plane (R := S)))

local notation "Ambient" => hilbertPlaneOver S a
local notation "π" => pullback.fst a (Spec.algebraMap S (Plane (R := S)))
local notation "p₂" => pullback.snd a (Spec.algebraMap S (Plane (R := S)))

/-- Evaluate plane polynomials at the ambient affine test point. -/
def hilbertPlaneEvaluation (f : Spec (CommRingCat.of R) ⟶ Ambient) :
    Plane (R := R) →+* R :=
  MvPolynomial.eval (fun v ↦ affinePointHom (f ≫ p₂) (MvPolynomial.X v))

theorem hilbertPlaneEvaluation_eq_of_snd (f : Spec (CommRingCat.of R) ⟶ Ambient)
    (b : Plane (R := S) →+* R) (hb : f ≫ p₂ = Spec.map (CommRingCat.ofHom b)) :
    hilbertPlaneEvaluation S a f = MvPolynomial.eval (fun v ↦ b (MvPolynomial.X v)) := by
  unfold hilbertPlaneEvaluation
  rw [hb, affinePointHom_specMap]
  rfl

theorem hilbertPlaneEvaluation_comp (f : Spec (CommRingCat.of R) ⟶ Ambient) (g : R →+* T) :
    (hilbertPlaneEvaluation S a (Spec.map (CommRingCat.ofHom g) ≫ f)).comp (MvPolynomial.map g) =
      g.comp (hilbertPlaneEvaluation S a f) := by
  unfold hilbertPlaneEvaluation
  rw [Category.assoc, affinePointHom_comp]
  exact eval_map_natural g _

variable {l : ℕ} (f : X ⟶ hilbertScheme S l)

/-- Pull an embedded Hilbert family back to the plane over the base scheme.
On every affine open, evaluate the ideal of the classified family at the
plane coordinate of that affine point. -/
def hilbertUniversalFamilyIdeal : Scheme.IdealSheafData Ambient where
  ideal U := (familyOfAffineHilbertPoint S l (U.2.fromSpec ≫ π ≫ f)).ideal.map
    (hilbertPlaneEvaluation S a U.2.fromSpec)
  map_ideal_basicOpen U b := by
    let V := (Ambient).affineBasicOpen b
    let i : op U.1 ⟶ op V.1 := (homOfLE ((Ambient).basicOpen_le b)).op
    let g := ((Ambient).presheaf.map i).hom
    have he : Spec.map (CommRingCat.ofHom g) ≫ U.2.fromSpec = V.2.fromSpec :=
      U.2.map_fromSpec V.2 i
    change (((familyOfAffineHilbertPoint S l (U.2.fromSpec ≫ π ≫ f)).ideal.map
        (hilbertPlaneEvaluation S a U.2.fromSpec)).map g) =
      (familyOfAffineHilbertPoint S l (V.2.fromSpec ≫ π ≫ f)).ideal.map
        (hilbertPlaneEvaluation S a V.2.fromSpec)
    rw [← he, Category.assoc, familyOfAffineHilbertPoint_baseChange, AffineFamily.baseChange_ideal,
      Ideal.map_map, Ideal.map_map, hilbertPlaneEvaluation_comp]

/-- The actual closed total space of the embedded family. -/
abbrev hilbertUniversalFamilyScheme : Scheme.{u} := (hilbertUniversalFamilyIdeal S a f).subscheme

/-- Projection of the embedded family to the classifying base. -/
def hilbertUniversalFamilyToBase : hilbertUniversalFamilyScheme S a f ⟶ X :=
  (hilbertUniversalFamilyIdeal S a f).subschemeι ≫ π

end QtSelection.Geometry.MonomialChart.Atlas
