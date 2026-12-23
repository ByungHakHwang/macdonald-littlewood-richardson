import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenStalkGerm
import QtSelection.Geometry.Canonical.SchemeModuleAffineSectionsStalkCohomology

/-!
# Cohomology of affine sections and their native ambient stalks
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex HomologicalComplex QtSelection.Geometry.Cohomology
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

/-- Native sections over the actual ring of functions on an open. -/
def schemeModuleSectionsOnOpen (U : X.Opens) : X.Modules ⥤ ModuleCat.{u} Γ(X, U) :=
  SheafOfModules.evaluation X.ringCatSheaf (op U)

instance (U : X.Opens) : (schemeModuleSectionsOnOpen U).Additive where
  map_add := rfl

local notation "SecRing" => Γ(X, U)
local notation "G" => schemeModuleSectionsOnOpen U
local notation "c" => ComplexShape.up ℤ
local notation "G₁" => Functor.mapHomologicalComplex (G) c

include hU in
private theorem affineOpenSectionsPreservesLeftHomology (K : CochainComplex X.Modules ℤ) (i : ℤ)
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent) : (G).PreservesLeftHomologyOf (K.sc i) := by
  let C₀ := K.sc i
  let _ : C₀.X₁.IsQuasicoherent := hK ((c).prev i)
  let _ : C₀.X₂.IsQuasicoherent := hK i
  let _ : C₀.X₃.IsQuasicoherent := hK ((c).next i)
  let _ : C₀.homology.IsQuasicoherent := schemeComplexHomology_isQuasicoherent K i hK
  let _ : (kernel C₀.g).IsQuasicoherent := isQuasicoherent_kernel C₀.g
  let _ : C₀.cycles.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso C₀.cyclesIsoKernel.symm inferInstance
  let T := ShortComplex.mk C₀.toCycles C₀.homologyπ C₀.toCycles_comp_homologyπ
  let _ : T.X₁.IsQuasicoherent := inferInstanceAs C₀.X₁.IsQuasicoherent
  let _ : T.X₂.IsQuasicoherent := inferInstanceAs C₀.cycles.IsQuasicoherent
  let _ : T.X₃.IsQuasicoherent := inferInstanceAs C₀.homology.IsQuasicoherent
  let f : X ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) := specULiftZIsTerminal.from X
  have hT := schemeLinearSections_exact_surjective_of_cokernel f U hU T C₀.homologyIsCokernel
  have hExact : (T.map (G)).Exact :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (T.map (G))).mpr hT.1
  let _ : Epi (T.map (G)).g := (ModuleCat.epi_iff_surjective _).mpr hT.2
  let _ : PreservesFiniteLimits (G) := SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _
  let _ : C₀.leftHomologyData.IsPreservedBy (G) :=
    { g := inferInstance
      f' := preservesColimit_of_preserves_colimit_cocone C₀.homologyIsCokernel
        ((CokernelCofork.isColimitMapCoconeEquiv _ (G)).symm hExact.gIsCokernel) }
  exact Functor.PreservesLeftHomologyOf.mk' (G) C₀.leftHomologyData

include hU in
/-- Cohomology of sections on an affine open agrees with sections of the
cohomology sheaf over that open's actual ring of functions. -/
def schemeModuleAffineOpenSectionsHomologyIso (K : CochainComplex X.Modules ℤ) (i : ℤ)
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent) :
    ((G₁).obj K).homology i ≅ (G).obj (K.homology i) := by
  let _ := affineOpenSectionsPreservesLeftHomology hU K i hK
  exact (K.sc i).mapHomologyIso (G)

include hU in
/-- The native affine cohomology comparison commutes with cochain maps. -/
theorem schemeModuleAffineOpenSectionsHomologyIso_naturality
    {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) (i : ℤ)
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent) (hL : ∀ j : ℤ, (L.X j).IsQuasicoherent) :
    homologyMap ((G₁).map g) i ≫ (schemeModuleAffineOpenSectionsHomologyIso hU L i hL).hom =
      (schemeModuleAffineOpenSectionsHomologyIso hU K i hK).hom ≫ (G).map (homologyMap g i) := by
  let _ := affineOpenSectionsPreservesLeftHomology hU K i hK
  let _ := affineOpenSectionsPreservesLeftHomology hU L i hL
  exact ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor X.Modules c i).map g) (G)

variable (y : PrimeSpectrum Γ(X, U))

local notation "x" => hU.fromSpec y
local notation "StalkRing" => X.presheaf.stalk (hU.fromSpec y)
local instance affineOpenCohomologyStalkAlgebra : Algebra SecRing StalkRing := schemeModuleAffineOpenStalkAlgebra hU y
local notation "E" => ModuleCat.extendScalars (algebraMap SecRing StalkRing)
local notation "F" => schemeModuleStalkFunctor X x
local notation "E₁" => Functor.mapHomologicalComplex (E) c
local notation "F₁" => Functor.mapHomologicalComplex (F) c

/-- The ambient stalk is flat over the ring of any of its affine neighborhoods. -/
theorem schemeModuleAffineOpenStalkFlat : Module.Flat SecRing StalkRing := by
  let _ : IsLocalization y.asIdeal.primeCompl StalkRing :=
    hU.isLocalization_stalk' y (schemeModuleAffineOpenStalkPointMem hU y)
  exact IsLocalization.flat StalkRing y.asIdeal.primeCompl

private instance : Module.Flat SecRing StalkRing := schemeModuleAffineOpenStalkFlat hU y
private instance : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} (algebraMap SecRing StalkRing)) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (schemeModuleAffineOpenStalkFlat hU y))

/-- The affine section germ after scalar extension is a natural map from
sections to the literal ambient stalk. -/
def schemeModuleAffineOpenStalkComparison : (G) ⋙ (E) ⟶ (F) where
  app M := by
    let _ : Module SecRing (schemeModuleStalk M x) := Module.compHom _ (algebraMap SecRing StalkRing)
    let _ : IsScalarTower SecRing StalkRing (schemeModuleStalk M x) := IsScalarTower.of_compHom _ _ _
    let l := (schemeModuleAffineOpenGerm hU y M).liftBaseChange StalkRing
    exact ConcreteCategory.ofHom (C := ModuleCat StalkRing) (X := ((G) ⋙ (E)).obj M)
      (Y := (F).obj M) l
  naturality M N g := by
    let _ : Module SecRing (schemeModuleStalk N x) := Module.compHom _ (algebraMap SecRing StalkRing)
    let _ : IsScalarTower SecRing StalkRing (schemeModuleStalk N x) := IsScalarTower.of_compHom _ _ _
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext (R := SecRing) (A := StalkRing) (M := StalkRing) (N := Γ(M, U))
      (P := schemeModuleStalk N x)
    intro r m
    change r • schemeModuleAffineOpenGerm hU y N (g.app U m) =
      schemeModuleStalkMap x g (r • schemeModuleAffineOpenGerm hU y M m)
    rw [map_smul]
    exact congrArg (fun z : schemeModuleStalk N x ↦ r • z)
      (schemeModuleStalkMap_germ x g U (schemeModuleAffineOpenStalkPointMem hU y) m).symm

theorem schemeModuleAffineOpenStalkComparison_tmul (M : X.Modules) (r : StalkRing) (m : Γ(M, U)) :
    (schemeModuleAffineOpenStalkComparison hU y).app M (r ⊗ₜ[SecRing] m) =
      r • schemeModuleStalkGerm M x U (schemeModuleAffineOpenStalkPointMem hU y) m := rfl

/-- For a quasicoherent module the affine section comparison is an isomorphism. -/
def schemeModuleAffineOpenStalkIso (M : X.Modules) [M.IsQuasicoherent] :
    (E).obj ((G).obj M) ≅ schemeModuleStalk M x := by
  let _ : Module SecRing (schemeModuleStalk M x) := Module.compHom _ (algebraMap SecRing StalkRing)
  let _ : IsScalarTower SecRing StalkRing (schemeModuleStalk M x) := IsScalarTower.of_compHom _ _ _
  let η := (schemeModuleAffineOpenStalkComparison hU y).app M
  let e := schemeModuleAffineOpenGerm_isBaseChange hU y M
  have he : η = e.equiv.toModuleIso.hom := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext (R := SecRing) (A := StalkRing) (M := StalkRing)
      (N := Γ(M, U)) (P := schemeModuleStalk M x)
    intro r m
    exact (schemeModuleAffineOpenStalkComparison_tmul hU y M r m).trans (e.equiv_tmul r m).symm
  let _ : IsIso η := he ▸ inferInstance
  exact asIso η

/-- On each degree the affine germ gives the same map as the cochain stalk. -/
def schemeModuleAffineOpenStalkComplexIso (K : CochainComplex X.Modules ℤ)
    (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent) : (E₁).obj ((G₁).obj K) ≅ (F₁).obj K := by
  let η := schemeModuleAffineOpenStalkComparison hU y
  refine HomologicalComplex.Hom.isoOfComponents (fun i ↦ ?_) ?_
  · let _ : (K.X i).IsQuasicoherent := hK i
    exact schemeModuleAffineOpenStalkIso hU y (K.X i)
  · intro i j hij
    exact (η.naturality (K.d i j)).symm

/-- Homology of the affine comparison cochain map is scalar extension of
the actual affine section-to-ambient-stalk homomorphism. -/
theorem schemeModuleAffineOpenStalkComplexIso_homology (K : CochainComplex X.Modules ℤ) (i : ℤ)
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent) :
    let _ : (K.homology i).IsQuasicoherent := schemeComplexHomology_isQuasicoherent K i hK
    homologyMap (schemeModuleAffineOpenStalkComplexIso hU y K hK).hom i ≫ ((K.sc i).mapHomologyIso (F)).hom =
      ((((G₁).obj K).sc i).mapHomologyIso (E)).hom ≫
        (E).map (schemeModuleAffineOpenSectionsHomologyIso hU K i hK).hom ≫
        (schemeModuleAffineOpenStalkIso hU y (K.homology i)).hom := by
  let S₀ := K.sc i
  let _ : (K.homology i).IsQuasicoherent := schemeComplexHomology_isQuasicoherent K i hK
  let _ : (G).PreservesLeftHomologyOf S₀ := affineOpenSectionsPreservesLeftHomology hU K i hK
  let h := S₀.leftHomologyData
  let _ : PreservesLimit (parallelPair S₀.g 0) (G) := ShortComplex.LeftHomologyData.IsPreservedBy.hg h (G)
  let _ : PreservesColimit (parallelPair h.f' 0) (G) := ShortComplex.LeftHomologyData.IsPreservedBy.hf' h (G)
  let _ : h.IsPreservedBy ((G) ⋙ (E)) := ⟨inferInstance, inferInstance⟩
  let _ : ((G) ⋙ (E)).PreservesLeftHomologyOf S₀ := Functor.PreservesLeftHomologyOf.mk' _ h
  let η := schemeModuleAffineOpenStalkComparison hU y
  have hnat := shortComplexMapHomologyIso_natTrans S₀ η
  have hmap : S₀.mapNatTrans η = (shortComplexFunctor _ c i).map
      (schemeModuleAffineOpenStalkComplexIso hU y K hK).hom := by
    apply ShortComplex.Hom.ext
    all_goals rfl
  rw [hmap, shortComplexMapHomologyIso_comp (G) (E) S₀] at hnat
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc] at hnat
  exact hnat

end QtSelection.Geometry.Canonical
