import QtSelection.Geometry.Character.PointDerivationEtaleHom
import Mathlib.AlgebraicGeometry.Stalk

/-!
# From an affine chart to the literal stalk at a rational point

The germ map from a chosen affine open to the actual stalk is formally
étale and commutes with the rational evaluations. Its spectrum is the
canonical stalk morphism restricted to the chosen open.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open TraceBridge

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option hygiene false
local notation "v" => Spec.map (CommRingCat.ofHom p.toRingHom)
local notation "y" => v (IsLocalRing.closedPoint K)
local notation "s" => Y.presheaf.stalk (i y)
set_option hygiene true

variable {A : Type u} [CommRing A] {Y : Scheme.{u}}
  (i : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion i] (x : PrimeSpectrum A)

private def affineOpenStalkIso :
    Y.presheaf.stalk (i x) ≅ (Spec (CommRingCat.of A)).presheaf.stalk x := by
  letI : IsIso (i.stalkMap x) :=
    ((IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion i›).2 x)
  exact asIso (i.stalkMap x)

/-- The germ map from the affine coordinate ring into the literal stalk
of the containing scheme. -/
def affineOpenStalkRingHom : A →+* Y.presheaf.stalk (i x) :=
  (affineOpenStalkIso i x).inv.hom.comp (StructureSheaf.toStalk A x).hom

/-- The affine germ map makes the actual stalk the localization of the
coordinate ring at the corresponding prime. -/
theorem affineOpenStalkRingHom_isLocalization :
    let : Algebra A (Y.presheaf.stalk (i x)) := (affineOpenStalkRingHom i x).toAlgebra
    IsLocalization x.asIdeal.primeCompl (Y.presheaf.stalk (i x)) := by
  let : Algebra A (Y.presheaf.stalk (i x)) := (affineOpenStalkRingHom i x).toAlgebra
  let : Algebra A ((Spec (CommRingCat.of A)).presheaf.stalk x) :=
    (StructureSheaf.toStalk A x).hom.toAlgebra
  let : IsLocalization.AtPrime ((Spec (CommRingCat.of A)).presheaf.stalk x) x.asIdeal :=
    inferInstanceAs (IsLocalization.AtPrime ((Spec.structureSheaf A).presheaf.stalk x) x.asIdeal)
  let e := (affineOpenStalkIso i x).commRingCatIsoToRingEquiv.symm
  let E : (Spec (CommRingCat.of A)).presheaf.stalk x ≃ₐ[A] Y.presheaf.stalk (i x) :=
    { toRingEquiv := e, commutes' := fun _ ↦ rfl }
  exact IsLocalization.isLocalization_of_algEquiv x.asIdeal.primeCompl E

/-- The spectrum of the affine germ map yields the canonical morphism
from the literal stalk after composing with the affine open immersion. -/
@[reassoc] theorem specMap_affineOpenStalkRingHom :
    Spec.map (CommRingCat.ofHom (affineOpenStalkRingHom i x)) ≫ i = Y.fromSpecStalk (i x) := by
  let e := affineOpenStalkIso i x
  change Spec.map (StructureSheaf.toStalk A x ≫ e.inv) ≫ i = _
  rw [Spec.map_comp, Category.assoc]
  have h := (Spec.fromSpecStalk_eq' (CommRingCat.of A) x).symm
  erw [h, ← Scheme.SpecMap_stalkMap_fromSpecStalk i]
  change Spec.map e.inv ≫ Spec.map e.hom ≫ Y.fromSpecStalk (i x) = _
  rw [← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]

variable {K : Type u} [Field K] [Algebra K A] (p : A →ₐ[K] K)

local notation "germ" => affineOpenStalkRingHom i y

/-- Evaluating a germ at the rational point recovers the original affine
point after precomposing with the affine germ map. -/
theorem stalkClosedPointTo_comp_affineOpenStalkRingHom :
    (Scheme.stalkClosedPointTo (v ≫ i)).hom.comp germ = p.toRingHom := by
  have h : Spec.map (CommRingCat.ofHom germ ≫ Scheme.stalkClosedPointTo (v ≫ i)) = v := by
    apply (cancel_mono i).mp
    rw [Spec.map_comp, Category.assoc, specMap_affineOpenStalkRingHom]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk (v ≫ i)
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

/-- The (K)-algebra structure on the literal stalk induced from an affine
(K)-chart. -/
abbrev affinePointStalkAlgebra : Algebra K s :=
  ((germ).comp (algebraMap K A)).toAlgebra

/-- The actual residue evaluation is an algebra map for the chart's
coefficient algebra. -/
def affinePointStalkEval :
    letI : Algebra K s := affinePointStalkAlgebra i p
    s →ₐ[K] K := by
  letI : Algebra K s := affinePointStalkAlgebra i p
  exact { toRingHom := (Scheme.stalkClosedPointTo (v ≫ i)).hom
          commutes' := fun k ↦
            (DFunLike.congr_fun (stalkClosedPointTo_comp_affineOpenStalkRingHom i p)
              (algebraMap K A k)).trans (p.commutes k) }

/-- The chart-induced scalar structure agrees with the structural
morphism restricted to the literal stalk. -/
theorem specAlgebraMap_affinePointStalkAlgebra
    (π : Y ⟶ Spec (CommRingCat.of K)) (hi : i ≫ π = Spec.algebraMap K A) :
    let : Algebra K s := affinePointStalkAlgebra i p
    Spec.algebraMap K s = Y.fromSpecStalk (i y) ≫ π := by
  change Spec.map (CommRingCat.ofHom (algebraMap K A) ≫ CommRingCat.ofHom germ) = _
  rw [Spec.map_comp]
  change Spec.map (CommRingCat.ofHom germ) ≫ Spec.algebraMap K A = _
  calc
    _ = Spec.map (CommRingCat.ofHom germ) ≫ i ≫ π :=
      congrArg (Spec.map (CommRingCat.ofHom germ) ≫ ·) hi.symm
    _ = _ := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ π) (specMap_affineOpenStalkRingHom i y))

variable {V : Type u} [AddCommGroup V] [Module K V]

end QtSelection.Geometry.Character
