import QtSelection.Geometry.MonomialChart.Atlas.Hilbert
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Affine points of the ambient nested Hilbert product
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S]

/-- The relative product in which the nested incidence is a closed subscheme. -/
abbrev nestedHilbertAmbient (n m : ℕ) : Scheme.{u} :=
  pullback (hilbertToBase S n) (hilbertToBase S m)

variable {R T : Type u} [CommRing R] [CommRing T]

@[instance_reducible]
private def hilbertPointAlgebra (n : ℕ)
    (f : Spec (CommRingCat.of R) ⟶ hilbertScheme S n) : Algebra S R :=
  (Spec.preimage (f ≫ hilbertToBase S n)).hom.toAlgebra

private theorem hilbertPointAlgebra_structural (n : ℕ)
    (f : Spec (CommRingCat.of R) ⟶ hilbertScheme S n) :
    let _ : Algebra S R := hilbertPointAlgebra S n f
    Spec.map (CommRingCat.ofHom (algebraMap S R)) = f ≫ hilbertToBase S n :=
  Spec.map_preimage _

/-- A morphism from an affine scheme determines a family over its coordinate ring. -/
def familyOfAffineHilbertPoint (n : ℕ)
    (f : Spec (CommRingCat.of R) ⟶ hilbertScheme S n) : AffineFamily PlaneVar R n := by
  let _ : Algebra S R := hilbertPointAlgebra S n f
  exact (hilbertFamilyNaturalIso S n).inv.app (CommAlgCat.of S R)
    ⟨f, (hilbertPointAlgebra_structural S n f).symm⟩

/-- Changing the affine coordinate ring changes the classifying family by scalar extension. -/
theorem familyOfAffineHilbertPoint_baseChange (n : ℕ)
    (f : Spec (CommRingCat.of R) ⟶ hilbertScheme S n) (g : R →+* T) :
    familyOfAffineHilbertPoint S n (Spec.map (CommRingCat.ofHom g) ≫ f) =
      (familyOfAffineHilbertPoint S n f).baseChange g := by
  let f' := Spec.map (CommRingCat.ofHom g) ≫ f
  let _ : Algebra S R := hilbertPointAlgebra S n f
  let _ : Algebra S T := hilbertPointAlgebra S n f'
  have hg : g.comp (algebraMap S R) = algebraMap S T := by
    have h : Spec.map (CommRingCat.ofHom (g.comp (algebraMap S R))) =
        Spec.map (CommRingCat.ofHom (algebraMap S T)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hilbertPointAlgebra_structural S n f,
        hilbertPointAlgebra_structural S n f', Category.assoc]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let g' : R →ₐ[S] T := ⟨g, fun s ↦ DFunLike.congr_fun hg s⟩
  let p : (affinePointFunctor (hilbertToBase S n)).obj (CommAlgCat.of S R) :=
    ⟨f, (hilbertPointAlgebra_structural S n f).symm⟩
  have h := congrArg
    (fun h : (affinePointFunctor (hilbertToBase S n)).obj (CommAlgCat.of S R) ⟶
        (affineFamilyFunctor S n).obj (CommAlgCat.of S T) => h p)
    ((hilbertFamilyNaturalIso S n).inv.naturality (CommAlgCat.ofHom g'))
  exact h

/-- Recover a given affine family from its classifying point. -/
theorem familyOfAffineHilbertPoint_eq_of_classifying [A : Algebra S R] (n : ℕ)
    (f : Spec (CommRingCat.of R) ⟶ hilbertScheme S n) (F : AffineFamily PlaneVar R n)
    (h : ((hilbertFamilyNaturalIso S n).hom.app (CommAlgCat.of S R) F).val = f) :
    familyOfAffineHilbertPoint S n f = F := by
  let e := (hilbertFamilyNaturalIso S n).app (CommAlgCat.of S R)
  have hf : f ≫ hilbertToBase S n = Spec.map (CommRingCat.ofHom (algebraMap S R)) := by
    rw [← h]
    exact (e.hom F).property
  have hA : hilbertPointAlgebra S n f = A := by
    apply Algebra.algebra_ext
    intro s
    exact DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Spec.map_injective
        ((hilbertPointAlgebra_structural S n f).trans hf))) s
  have aux (B : Algebra S R) (hB : B = A)
      (hfB : let _ : Algebra S R := B
             f ≫ hilbertToBase S n = Spec.map (CommRingCat.ofHom (algebraMap S R))) :
      let _ : Algebra S R := B
      (hilbertFamilyNaturalIso S n).inv.app (CommAlgCat.of S R) ⟨f, hfB⟩ = F := by
    subst B
    have he : e.hom F = ⟨f, hfB⟩ := Subtype.ext h
    change e.inv ⟨f, hfB⟩ = F
    rw [← he]
    exact congrArg (fun k : (affineFamilyFunctor S n).obj (CommAlgCat.of S R) ⟶
      (affineFamilyFunctor S n).obj (CommAlgCat.of S R) => k F) e.hom_inv_id
  exact aux _ hA (hilbertPointAlgebra_structural S n f).symm

/-- The extracted family classifies back to the original affine point. -/
theorem familyOfAffineHilbertPoint_classifies [Algebra S R] (n : ℕ)
    (f : Spec (CommRingCat.of R) ⟶ hilbertScheme S n)
    (hf : f ≫ hilbertToBase S n = Spec.map (CommRingCat.ofHom (algebraMap S R))) :
    ((hilbertFamilyNaturalIso S n).hom.app (CommAlgCat.of S R)
      (familyOfAffineHilbertPoint S n f)).val = f := by
  let e := (hilbertFamilyNaturalIso S n).app (CommAlgCat.of S R)
  let p : (affinePointFunctor (hilbertToBase S n)).obj (CommAlgCat.of S R) := ⟨f, hf⟩
  have h : (e.hom (e.inv p)).val = f :=
    congrArg (fun k : (affinePointFunctor (hilbertToBase S n)).obj (CommAlgCat.of S R) ⟶
      (affinePointFunctor (hilbertToBase S n)).obj (CommAlgCat.of S R) => (k p).val)
      e.inv_hom_id
  rw [familyOfAffineHilbertPoint_eq_of_classifying S n f (e.inv p) h]
  exact h

/-- Two affine points over the same structural map agree when their families agree. -/
theorem familyOfAffineHilbertPoint_injective_of_overBase (n : ℕ)
    (f g : Spec (CommRingCat.of R) ⟶ hilbertScheme S n)
    (h : f ≫ hilbertToBase S n = g ≫ hilbertToBase S n)
    (hfg : familyOfAffineHilbertPoint S n f = familyOfAffineHilbertPoint S n g) : f = g := by
  let _ : Algebra S R := hilbertPointAlgebra S n f
  have hf := (hilbertPointAlgebra_structural S n f).symm
  have hg := h.symm.trans hf
  rw [← familyOfAffineHilbertPoint_classifies S n f hf,
    ← familyOfAffineHilbertPoint_classifies S n g hg, hfg]

/-- The first family classified by an affine morphism to the relative product. -/
def nestedHilbertFirstFamily (n m : ℕ)
    (f : Spec (CommRingCat.of R) ⟶ nestedHilbertAmbient S n m) : AffineFamily PlaneVar R n :=
  familyOfAffineHilbertPoint S n (f ≫ pullback.fst _ _)

/-- The second family classified by an affine morphism to the relative product. -/
def nestedHilbertSecondFamily (n m : ℕ)
    (f : Spec (CommRingCat.of R) ⟶ nestedHilbertAmbient S n m) : AffineFamily PlaneVar R m :=
  familyOfAffineHilbertPoint S m (f ≫ pullback.snd _ _)

@[simp]
theorem nestedHilbertFirstFamily_baseChange (n m : ℕ)
    (f : Spec (CommRingCat.of R) ⟶ nestedHilbertAmbient S n m) (g : R →+* T) :
    nestedHilbertFirstFamily S n m (Spec.map (CommRingCat.ofHom g) ≫ f) =
      (nestedHilbertFirstFamily S n m f).baseChange g := by
  unfold nestedHilbertFirstFamily
  rw [Category.assoc, familyOfAffineHilbertPoint_baseChange]

@[simp]
theorem nestedHilbertSecondFamily_baseChange (n m : ℕ)
    (f : Spec (CommRingCat.of R) ⟶ nestedHilbertAmbient S n m) (g : R →+* T) :
    nestedHilbertSecondFamily S n m (Spec.map (CommRingCat.ofHom g) ≫ f) =
      (nestedHilbertSecondFamily S n m f).baseChange g := by
  unfold nestedHilbertSecondFamily
  rw [Category.assoc, familyOfAffineHilbertPoint_baseChange]

end QtSelection.Geometry.MonomialChart.Atlas
