import QtSelection.Geometry.Canonical.SchemeModuleDualHom

/-!
# Finite biproducts in the source of scheme module internal Hom

The projections of the internal Hom biproduct are precomposition by the
original inclusions. This also identifies the entries of the morphism induced
by precomposition with a map between biproducts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u i j

namespace QtSelection.Geometry.Canonical

variable {X : Scheme.{u}} {I : Type i} {J : Type j} [Fintype I] [Fintype J]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

private def schemeModuleInternalHomBicone (N : X.Modules) (M : I → X.Modules) :
    Bicone (fun i => schemeModuleInternalHom (M i) N) where
  pt := schemeModuleInternalHom (⨁ M) N
  π i := schemeModuleInternalHomPrecomp (biproduct.ι M i)
  ι i := schemeModuleInternalHomPrecomp (biproduct.π M i)
  ι_π i j := by
    rw [← schemeModuleInternalHomPrecomp_comp]
    by_cases h : i = j
    · subst j
      simp
    · rw [biproduct.ι_π_ne M (Ne.symm h), dite_eq_right h, schemeModuleInternalHomPrecomp_zero]

private theorem schemeModuleInternalHomBicone_total (N : X.Modules) (M : I → X.Modules) :
    ∑ i, (schemeModuleInternalHomBicone N M).π i ≫ (schemeModuleInternalHomBicone N M).ι i =
      𝟙 (schemeModuleInternalHomBicone N M).pt := by
  let F := schemeModuleInternalHomFunctor N
  calc
    _ = ∑ i, F.map (biproduct.π M i ≫ biproduct.ι M i).op := by
      apply Finset.sum_congr rfl
      intro i _
      exact (schemeModuleInternalHomPrecomp_comp (N := N) (biproduct.π M i) (biproduct.ι M i)).symm
    _ = F.map (∑ i, biproduct.π M i ≫ biproduct.ι M i).op := by rw [op_sum, F.map_sum]
    _ = _ := by rw [biproduct.total]; exact F.map_id _

/-- Internal Hom into a fixed target takes finite biproducts in its source to
finite biproducts of internal Hom sheaves. -/
def schemeModuleInternalHomBiproductIso (N : X.Modules) (M : I → X.Modules) :
    schemeModuleInternalHom (⨁ M) N ≅ ⨁ fun i => schemeModuleInternalHom (M i) N :=
  biproduct.uniqueUpToIso _ (isBilimitOfTotal _ (schemeModuleInternalHomBicone_total N M))

@[reassoc (attr := simp)]
theorem schemeModuleInternalHomBiproductIso_hom_π (N : X.Modules) (M : I → X.Modules) (i : I) :
    (schemeModuleInternalHomBiproductIso N M).hom ≫
      biproduct.π (fun i => schemeModuleInternalHom (M i) N) i =
    schemeModuleInternalHomPrecomp (biproduct.ι M i) :=
  biproduct.lift_π _ _

@[reassoc (attr := simp)]
theorem schemeModuleInternalHomBiproductIso_ι_inv (N : X.Modules) (M : I → X.Modules) (i : I) :
    biproduct.ι (fun i => schemeModuleInternalHom (M i) N) i ≫
      (schemeModuleInternalHomBiproductIso N M).inv =
    schemeModuleInternalHomPrecomp (biproduct.π M i) :=
  biproduct.ι_desc _ _

/-- The reversed entry of an internal Hom map is precomposition by the
corresponding entry of the original map. -/
theorem schemeModuleInternalHomBiproductIso_precomp_entry (N : X.Modules)
    (M : I → X.Modules) (P : J → X.Modules) (f : (⨁ M) ⟶ (⨁ P)) (i : I) (j : J) :
    biproduct.ι (fun j => schemeModuleInternalHom (P j) N) j ≫
      (schemeModuleInternalHomBiproductIso N P).inv ≫ schemeModuleInternalHomPrecomp f ≫
        (schemeModuleInternalHomBiproductIso N M).hom ≫
          biproduct.π (fun i => schemeModuleInternalHom (M i) N) i =
    schemeModuleInternalHomPrecomp (biproduct.ι M i ≫ f ≫ biproduct.π P j) := by
  rw [schemeModuleInternalHomBiproductIso_ι_inv_assoc,
    schemeModuleInternalHomBiproductIso_hom_π]
  simp only [schemeModuleInternalHomPrecomp_comp, Category.assoc]

end QtSelection.Geometry.Canonical
