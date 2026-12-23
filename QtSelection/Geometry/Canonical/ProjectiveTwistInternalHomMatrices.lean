import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistInternalHomEntry

/-!
# Internal Hom of homogeneous matrices of projective twists

For finite families of sufficiently negative twists, the internal Hom into the
canonical line is the biproduct of the complementary positive twists. Under
these isomorphisms, precomposition has the transposed polynomial entries.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits

universe u i j

namespace QtSelection.Geometry.Canonical

variable {X : Scheme.{u}} {I : Type i} {J : Type j} [Fintype I] [Fintype J]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- Entrywise comparisons with internal Hom give a comparison of the induced maps on biproducts. -/
private theorem schemeModuleInternalHomBiproduct_precomp_naturality (N : X.Modules)
    (A C : I → X.Modules) (B D : J → X.Modules)
    (α : ∀ i, C i ≅ schemeModuleInternalHom (A i) N)
    (β : ∀ j, D j ≅ schemeModuleInternalHom (B j) N)
    (f : (⨁ A) ⟶ (⨁ B)) (g : (⨁ D) ⟶ (⨁ C))
    (h : ∀ i j, (β j).hom ≫ schemeModuleInternalHomPrecomp (biproduct.ι A i ≫ f ≫ biproduct.π B j) =
      (biproduct.ι D j ≫ g ≫ biproduct.π C i) ≫ (α i).hom) :
    (biproduct.mapIso β ≪≫ (schemeModuleInternalHomBiproductIso N B).symm).hom ≫
      schemeModuleInternalHomPrecomp (N := N) f =
    g ≫ (biproduct.mapIso α ≪≫ (schemeModuleInternalHomBiproductIso N A).symm).hom := by
  let Aiso := schemeModuleInternalHomBiproductIso N A
  apply (cancel_mono Aiso.hom).1
  apply biproduct.hom_ext
  intro i
  apply biproduct.hom_ext'
  intro j
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Aiso, Iso.inv_hom_id_assoc]
  have hβ : biproduct.ι D j ≫ (biproduct.mapIso β).hom =
      (β j).hom ≫ biproduct.ι (fun j => schemeModuleInternalHom (B j) N) j :=
    by rw [biproduct.mapIso_hom, biproduct.ι_map]
  have hα : (biproduct.mapIso α).hom ≫ biproduct.π (fun i => schemeModuleInternalHom (A i) N) i =
      biproduct.π C i ≫ (α i).hom := by rw [biproduct.mapIso_hom, biproduct.map_π]
  rw [← Category.assoc (biproduct.ι D j) (biproduct.mapIso β).hom, hβ, Category.assoc,
    schemeModuleInternalHomBiproductIso_precomp_entry, hα]
  simpa only [Category.assoc] using h i j

open ProjectiveSpace in
private theorem schemeModuleInternalHomBiproduct_precomp_sheafMatrix (N : X.Modules)
    (A C : I → X.Modules) (B D : J → X.Modules)
    (α : ∀ i, C i ≅ schemeModuleInternalHom (A i) N)
    (β : ∀ j, D j ≅ schemeModuleInternalHom (B j) N)
    (f : ∀ j i, A i ⟶ B j) (g : ∀ i j, D j ⟶ C i)
    (h : ∀ i j, (β j).hom ≫ schemeModuleInternalHomPrecomp (f j i) = g i j ≫ (α i).hom) :
    (biproduct.mapIso β ≪≫ (schemeModuleInternalHomBiproductIso N B).symm).hom ≫
      schemeModuleInternalHomPrecomp (N := N) (finiteSheafMatrixMap A B f) =
    finiteSheafMatrixMap D C g ≫ (biproduct.mapIso α ≪≫ (schemeModuleInternalHomBiproductIso N A).symm).hom := by
  apply schemeModuleInternalHomBiproduct_precomp_naturality
  intro i j
  simpa only [finiteSheafMatrixMap_component] using h i j


open ProjectiveSpace in
private theorem schemeModuleInternalHomBiproduct_precomp_namedSheafMatrix
    (N : X.Modules) (A C : I → X.Modules) (B D : J → X.Modules)
    (α : ∀ i, C i ≅ schemeModuleInternalHom (A i) N)
    (β : ∀ j, D j ≅ schemeModuleInternalHom (B j) N)
    (f : ∀ j i, A i ⟶ B j) (g : ∀ i j, D j ⟶ C i)
    (φ : (⨁ C) ⟶ schemeModuleInternalHom (⨁ A) N)
    (ψ : (⨁ D) ⟶ schemeModuleInternalHom (⨁ B) N)
    (F : (⨁ A) ⟶ (⨁ B)) (G : (⨁ D) ⟶ (⨁ C))
    (hφ : φ = (biproduct.mapIso α ≪≫ (schemeModuleInternalHomBiproductIso N A).symm).hom)
    (hψ : ψ = (biproduct.mapIso β ≪≫ (schemeModuleInternalHomBiproductIso N B).symm).hom)
    (hF : F = finiteSheafMatrixMap A B f) (hG : G = finiteSheafMatrixMap D C g)
    (h : ∀ i j, (β j).hom ≫ schemeModuleInternalHomPrecomp (f j i) = g i j ≫ (α i).hom) :
    ψ ≫ schemeModuleInternalHomPrecomp (N := N) F = G ≫ φ := by
  rw [hφ, hψ, hF, hG]
  exact schemeModuleInternalHomBiproduct_precomp_sheafMatrix N A C B D α β f g h

end QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

local notation "K" => (m + 1 + 1)
local notation "Neg" => negativeTwistingSheaf R (m + 1)
local notation "Pos" => positiveTwistingSheaf R (m + 1)
local notation "ω" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R (m + 1)) (m + 1)

variable {I : Type i} {J : Type j} [Fintype I] [Fintype J]

set_option linter.defProp false in
/-- Precomposition by a homogeneous matrix agrees with its transpose between the
complementary positive-twist biproducts. -/
def projectiveTwistSheafComplementInternalHomIso_precomp_matrix (a c : I → ℕ) (b d : J → ℕ)
    (ha : ∀ i, a i = K + c i) (hb : ∀ j, b j = K + d j)
    (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j)) :=
  schemeModuleInternalHomBiproduct_precomp_namedSheafMatrix ω (Neg ∘ a) (Pos ∘ c)
    (Neg ∘ b) (Pos ∘ d) (fun i => projectiveTwistComplementInternalHomIso R m (ha i))
    (fun j => projectiveTwistComplementInternalHomIso R m (hb j))
    (fun j i => projectiveTwistMatrixEntrySheaf R m (p j i))
    (fun i j => projectiveTwistMatrixEntryPositiveSheaf R m (ha i) (hb j) (p j i))
    (projectiveTwistSheafComplementInternalHomIso R m a c ha).hom
    (projectiveTwistSheafComplementInternalHomIso R m b d hb).hom
    (projectiveTwistSheafMatrixMap R m a b p)
    (projectivePositiveTwistSheafMatrixMap R m a c b d ha hb p)
    rfl rfl rfl rfl
    (fun i j => projectiveTwistComplementInternalHomIso_precomp_entry R m (ha i) (hb j) (p j i))

end QtSelection.Geometry.Canonical.ProjectiveSpace
