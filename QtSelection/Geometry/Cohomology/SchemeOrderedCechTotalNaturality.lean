import QtSelection.Geometry.Cohomology.SchemeOrderedCechHorizontalDerived
import QtSelection.Geometry.Cohomology.BicomplexRowTruncationNaturality

/-!
# Naturality of horizontal Čech total comparisons

The transposition of a bicomplex, its concentrated horizontal comparison, and
the passage to the global sections of the cohomology sheaf commute with maps
of the original complexes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open Stacks.CategoryTheory.CechComplex
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R]

local notation "c" => ComplexShape.up ℤ

set_option backward.isDefEq.respectTransparency false in
/-- The symmetry of the total complex is natural in morphisms of bicomplexes. -/
@[reassoc]
theorem totalFlipIso_inv_naturality
    {K L : HomologicalComplex₂ (ModuleCat.{u} R) c c} (g : K ⟶ L) :
    total.map g c ≫ (L.totalFlipIso c).inv =
      (K.totalFlipIso c).inv ≫ total.map ((flipFunctor (ModuleCat.{u} R) c c).map g) c := by
  apply HomologicalComplex.Hom.ext
  funext j
  simp only [HomologicalComplex.comp_f]
  apply HomologicalComplex₂.total.hom_ext c
  intro i k h
  simp only [ιTotal_map_assoc, ιTotal_totalFlipIso_f_inv,
    ιTotal_totalFlipIso_f_inv_assoc, Linear.comp_units_smul, Linear.units_smul_comp, ιTotal_map,
    flipFunctor_map_f_f]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The horizontally concentrated total-cohomology comparison is natural. -/
@[reassoc]
theorem boundedBicomplexTotalSingleHorizontalCohomologyIso_naturality
    {K L : HomologicalComplex₂ (ModuleCat.{u} R) c c} (g : K ⟶ L) (a b a' b' p n : ℤ)
    (hK : ∀ q, q ∉ Finset.Icc a b → ∀ r, IsZero ((K.X r).X q))
    (hL : ∀ q, q ∉ Finset.Icc a' b' → ∀ r, IsZero ((L.X r).X q))
    (hcK : ∀ q r, r ≠ p → IsZero ((bicomplexRow K q).homology r))
    (hcL : ∀ q r, r ≠ p → IsZero ((bicomplexRow L q).homology r)) :
    homologyMap (total.map g c) n ≫
      (boundedBicomplexTotalSingleHorizontalCohomologyIso L a' b' p n hL hcL).hom =
    (boundedBicomplexTotalSingleHorizontalCohomologyIso K a b p n hK hcK).hom ≫
      homologyMap (bicomplexRowCohomologyMap g p) (n - p) := by
  let H := homologyFunctor (ModuleCat.{u} R) c n
  let g' := (flipFunctor (ModuleCat.{u} R) c c).map g
  have hs : H.map (total.map g c) ≫ H.map (L.totalFlipIso c).inv =
      H.map (K.totalFlipIso c).inv ≫ H.map (total.map g' c) := by
    rw [← H.map_comp, totalFlipIso_inv_naturality, H.map_comp]
  let eK := boundedBicomplexTotalSingleCohomologyRowIso K.flip a b p n hK hcK
  let eL := boundedBicomplexTotalSingleCohomologyRowIso L.flip a' b' p n hL hcL
  change H.map (total.map g c) ≫ H.map (L.totalFlipIso c).inv ≫ eL.hom =
      (H.map (K.totalFlipIso c).inv ≫ eK.hom) ≫ homologyMap (bicomplexRowCohomologyMap g p) (n - p)
  rw [← Category.assoc, hs, Category.assoc, Category.assoc]
  exact congrArg (fun k ↦ H.map (K.totalFlipIso c).inv ≫ k)
    (boundedBicomplexTotalSingleCohomologyRowIso_naturality g' a b a' b' p n hK hL hcK hcL)

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)
  (hInter : ∀ j (x : IncreasingCech.Index ι j), IsAffineOpen (inter U x.val))

/-- The map on total Čech complexes induced by a map of sheaf complexes. -/
abbrev orderedSchemeCechTotalMap {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) :
    orderedSchemeCechTotal f U K ⟶ orderedSchemeCechTotal f U L :=
  total.map (orderedSchemeCechBicomplexMap f U g) c

set_option backward.isDefEq.respectTransparency false in
/-- For a fixed concentration degree, the total-to-cohomology-sheaf comparison commutes
with maps of the actual sheaf complexes. -/
@[reassoc]
theorem orderedSchemeCechTotalHomologyIsoOfConcentrated_naturality [Fintype ι]
    {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) (p n : ℤ)
    (hTermK : ∀ i, (K.X i).IsQuasicoherent) (hTermL : ∀ i, (L.X i).IsQuasicoherent)
    (hKp : (K.homology p).IsQuasicoherent) (hLp : (L.homology p).IsQuasicoherent)
    (hK : ∀ i, i ≠ p → IsZero (K.homology i)) (hL : ∀ i, i ≠ p → IsZero (L.homology i)) :
    homologyMap (orderedSchemeCechTotalMap f U g) n ≫
      (orderedSchemeCechTotalHomologyIsoOfConcentrated f U hInter L p n hTermL hLp hL).hom =
    (orderedSchemeCechTotalHomologyIsoOfConcentrated f U hInter K p n hTermK hKp hK).hom ≫
      homologyMap ((orderedSchemeCechIntFunctor f U).map (homologyMap g p)) (n - p) := by
  simp only [orderedSchemeCechTotalHomologyIsoOfConcentrated, Iso.trans_hom, Category.assoc,
    HomologicalComplex.homologyMapIso_hom]
  rw [boundedBicomplexTotalSingleHorizontalCohomologyIso_naturality_assoc]
  simp only [← HomologicalComplex.homologyMap_comp]
  rw [orderedSchemeCechRowCohomologyIso_naturality]

section GlobalSections

variable (V : X.OrderedAffineCover)
  (hV : ∀ j (x : IncreasingCech.Index V.ι j), IsAffineOpen (inter V.U x.val))

private theorem homologyMap_reindex {A B : CochainComplex (ModuleCat.{u} R) ℤ}
    (g : A ⟶ B) {i j : ℤ} (h : i = j) :
    homologyMap g i ≫ eqToHom (congrArg (fun n ↦ B.homology n) h) =
      eqToHom (congrArg (fun n ↦ A.homology n) h) ≫ homologyMap g j := by
  subst j
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The total-degree comparison with global sections of the cohomology sheaf is natural. -/
@[reassoc]
theorem orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated_naturality
    {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) (p : ℤ)
    (hTermK : ∀ i, (K.X i).IsQuasicoherent) (hTermL : ∀ i, (L.X i).IsQuasicoherent)
    (hKp : (K.homology p).IsQuasicoherent) (hLp : (L.homology p).IsQuasicoherent)
    (hK : ∀ i, i ≠ p → IsZero (K.homology i)) (hL : ∀ i, i ≠ p → IsZero (L.homology i)) :
    homologyMap (orderedSchemeCechTotalMap f V.U g) p ≫
      (orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated f V hV L p hTermL hLp hL).hom =
    (orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated f V hV K p hTermK hKp hK).hom ≫
      (schemeLinearSections f ⊤).map (homologyMap g p) := by
  let F := orderedSchemeCechIntFunctor f V.U
  let e := orderedSchemeCechIntGlobalSectionsIso f V
  let a := (orderedSchemeCechTotalHomologyIsoOfConcentrated f V.U hV K p p hTermK hKp hK).hom
  let X₀ := F.obj (K.homology p)
  let Y₀ := F.obj (L.homology p)
  let φ := F.map (homologyMap g p)
  let hi : p - p = (0 : ℤ) := sub_self p
  let sX := eqToHom (congrArg (fun n ↦ X₀.homology n) hi)
  let sY := eqToHom (congrArg (fun n ↦ Y₀.homology n) hi)
  simp only [orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated, Iso.trans_hom, Category.assoc,
    eqToIso.hom]
  rw [orderedSchemeCechTotalHomologyIsoOfConcentrated_naturality_assoc]
  change a ≫ homologyMap φ (p - p) ≫ sY ≫ e.hom.app (L.homology p) =
    a ≫ sX ≫ e.hom.app (K.homology p) ≫ (schemeLinearSections f ⊤).map (homologyMap g p)
  rw [reassoc_of% (homologyMap_reindex φ hi)]
  exact congrArg (fun m ↦ a ≫ sX ≫ m) (e.hom.naturality (homologyMap g p))

/-- The natural comparison in the concentration degree, with the target written as
the actual degree-zero right-derived section module. -/
def orderedSchemeCechTotalDerivedZeroIsoOfConcentrated
    (K : CochainComplex X.Modules ℤ) (p : ℤ) (hTerm : ∀ i, (K.X i).IsQuasicoherent)
    (hHp : (K.homology p).IsQuasicoherent) (hK : ∀ i, i ≠ p → IsZero (K.homology i)) :
    (orderedSchemeCechTotal f V.U K).homology p ≅
      ((schemeLinearSections f ⊤).rightDerived 0).obj (K.homology p) :=
  orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated f V hV K p hTerm hHp hK ≪≫
    ((schemeLinearSections f ⊤).rightDerivedZeroIsoSelf.symm.app (K.homology p))

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero derived comparison respects maps of the original sheaf complexes. -/
@[reassoc]
theorem orderedSchemeCechTotalDerivedZeroIsoOfConcentrated_naturality
    {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) (p : ℤ)
    (hTermK : ∀ i, (K.X i).IsQuasicoherent) (hTermL : ∀ i, (L.X i).IsQuasicoherent)
    (hKp : (K.homology p).IsQuasicoherent) (hLp : (L.homology p).IsQuasicoherent)
    (hK : ∀ i, i ≠ p → IsZero (K.homology i)) (hL : ∀ i, i ≠ p → IsZero (L.homology i)) :
    homologyMap (orderedSchemeCechTotalMap f V.U g) p ≫
      (orderedSchemeCechTotalDerivedZeroIsoOfConcentrated f V hV L p hTermL hLp hL).hom =
    (orderedSchemeCechTotalDerivedZeroIsoOfConcentrated f V hV K p hTermK hKp hK).hom ≫
      ((schemeLinearSections f ⊤).rightDerived 0).map (homologyMap g p) := by
  simp only [orderedSchemeCechTotalDerivedZeroIsoOfConcentrated, Iso.trans_hom, Category.assoc]
  rw [orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated_naturality_assoc]
  exact congrArg (fun m ↦
    (orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated f V hV K p hTermK hKp hK).hom ≫ m)
    (((schemeLinearSections f ⊤).rightDerivedZeroIsoSelf.inv).naturality (homologyMap g p))

end GlobalSections

end QtSelection.Geometry.Cohomology
