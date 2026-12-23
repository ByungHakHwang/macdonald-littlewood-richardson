import QtSelection.Geometry.MonomialChart.Atlas.PrincipalOpen
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalCoproduct
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# The product of labelled affine plane families

The spectrum of the labelled plane coproduct is the product of the labelled
plane quotients in the category of schemes over the spectrum of the base ring.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane)

variable (R : Type u) [CommRing R]

private def affineOver (A : Type u) [CommRing A] [Algebra R A] :
    Over (Spec (CommRingCat.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

private def affineOverMap {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) : affineOver R B ⟶ affineOver R A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (spec_algHom_comp_algebraMap f)

private def specRingMap {X : Scheme.{u}} {A : CommRingCat.{u}} (f : X ⟶ Spec A) : A ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso A).inv ≫ f.appTop

private theorem specRingMap_comp {X : Scheme.{u}} {A B : CommRingCat.{u}}
    (f : X ⟶ Spec B) (g : A ⟶ B) : specRingMap (f ≫ Spec.map g) = g ≫ specRingMap f := by
  rw [specRingMap, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

private abbrev relativeGlobalSections (X : Over (Spec (CommRingCat.of R))) : CommRingCat.{u} :=
  Γ(X.left, ⊤)

local instance relativeGlobalSectionsAlgebra (X : Over (Spec (CommRingCat.of R))) :
    Algebra R (relativeGlobalSections R X) := (specRingMap X.hom).hom.toAlgebra

private def affineOverHomEquiv (X : Over (Spec (CommRingCat.of R)))
    (A : Type u) [CommRing A] [Algebra R A] :
    (X ⟶ affineOver R A) ≃ (A →ₐ[R] relativeGlobalSections R X) where
  toFun f :=
    { __ := (specRingMap f.left).hom
      commutes' := fun r ↦ by
        have h := (specRingMap_comp f.left (CommRingCat.ofHom (algebraMap R A))).symm.trans
          (congrArg specRingMap f.w)
        exact congrArg (fun k : CommRingCat.of R ⟶ relativeGlobalSections R X ↦ k.hom r) h }
  invFun f :=
    Over.homMk ((ΓSpec.adjunction.homEquiv X.left (op (CommRingCat.of A)))
      (CommRingCat.ofHom f.toRingHom).op) (by
        apply ext_to_Spec
        change specRingMap (_ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))) = specRingMap X.hom
        rw [specRingMap_comp, specRingMap, ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
        apply CommRingCat.hom_ext
        exact RingHom.ext f.commutes)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply ext_to_Spec
    change specRingMap ((ΓSpec.adjunction.homEquiv X.left (op (CommRingCat.of A)))
      (specRingMap f.left).op) = specRingMap f.left
    exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _
  right_inv f := by
    ext a
    exact congrArg (fun k : CommRingCat.of A ⟶ relativeGlobalSections R X ↦ k.hom a)
      (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom f.toRingHom))

private theorem affineOverHomEquiv_natural (X : Over (Spec (CommRingCat.of R)))
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : X ⟶ affineOver R B) (g : A →ₐ[R] B) :
    affineOverHomEquiv R X A (f ≫ affineOverMap R g) =
      (affineOverHomEquiv R X B f).comp g := by
  apply AlgHom.ext
  intro a
  exact congrArg (fun k : CommRingCat.of A ⟶ relativeGlobalSections R X ↦ k.hom a)
    (specRingMap_comp f.left (CommRingCat.ofHom g.toRingHom))

variable {R} (I : Ideal (Plane (R := R)))

/-- The plane quotient as a scheme over the base. -/
def planeQuotientOver : Over (Spec (CommRingCat.of R)) := affineOver R (Plane (R := R) ⧸ I)

variable (ι : Type u)

/-- The labelled scheme over the base, given by the spectrum of the coproduct presentation. -/
def labelledPlaneOver : Over (Spec (CommRingCat.of R)) := affineOver R (labelledPlaneRing I ι)

/-- The projection to one labelled quotient, over the base. -/
def labelledPlaneProjection (i : ι) : labelledPlaneOver I ι ⟶ planeQuotientOver I :=
  affineOverMap R (labelledPlaneInclusion I i)

/-- The cone of labelled projections over the base. -/
def labelledPlaneFan : Fan (fun _ : ι ↦ planeQuotientOver I) :=
  Fan.mk (labelledPlaneOver I ι) (labelledPlaneProjection I ι)

/-- The labelled presentation is the product of the plane quotient schemes over the base. -/
def labelledPlaneFanIsLimit : IsLimit (labelledPlaneFan I ι) := by
  refine Fan.IsLimit.mk _ (fun s ↦ (affineOverHomEquiv R s.pt (labelledPlaneRing I ι)).symm
    (labelledPlaneLift I (fun i ↦ affineOverHomEquiv R s.pt (Plane (R := R) ⧸ I) (s.proj i))))
    ?_ ?_
  · intro s i
    apply (affineOverHomEquiv R s.pt (Plane (R := R) ⧸ I)).injective
    change affineOverHomEquiv R s.pt _ (_ ≫ affineOverMap R (labelledPlaneInclusion I i)) = _
    rw [affineOverHomEquiv_natural, Equiv.apply_symm_apply, labelledPlaneLift_comp]
  · intro s m hm
    apply (affineOverHomEquiv R s.pt (labelledPlaneRing I ι)).injective
    rw [Equiv.apply_symm_apply]
    apply labelledPlaneHom_ext I
    intro i
    rw [labelledPlaneLift_comp]
    exact (affineOverHomEquiv_natural R s.pt m (labelledPlaneInclusion I i)).symm.trans
      (congrArg (affineOverHomEquiv R s.pt (Plane (R := R) ⧸ I)) (hm i))

end QtSelection.Geometry.MonomialChart.Atlas
