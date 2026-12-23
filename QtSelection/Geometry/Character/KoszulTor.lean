import QtSelection.Geometry.Character.KoszulResolution
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# Tor computed by the Koszul resolution

For weakly regular equations, tensoring the Koszul resolution with a module
computes the left-derived tensor product with the quotient by the equations.
-/

noncomputable section

universe u

namespace QtSelection.Geometry.Koszul

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory RingTheory.Sequence

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The Koszul complex with coefficients in the module `M`. -/
abbrev tensorComplex (a : Fin n → R) (M : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ((tensorLeft M).mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex (finEquations a))

/-- The differential after tensoring is the left tensor of the subset boundary. -/
theorem tensorComplex_d_hom (a : Fin n → R) (M : ModuleCat.{u} R) (p : ℕ) :
    ((tensorComplex a M).d (p + 1) p).hom = (gradeBoundary (finEquations a) p).lTensor M := by
  change (M ◁ (complex (finEquations a)).d (p + 1) p).hom = _
  rw [ModuleCat.hom_whiskerLeft, complex_d_succ]
  rfl

/-- Tensoring the identity on the Koszul complex with a map of coefficient modules. -/
abbrev tensorComplexMap (a : Fin n → R) {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    tensorComplex a M ⟶ tensorComplex a N :=
  (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat.{u} R)).map f)
    (ComplexShape.down ℕ)).app (complex (finEquations a))

@[simp]
theorem tensorComplexMap_f_hom (a : Fin n → R) {M N : ModuleCat.{u} R} (f : M ⟶ N) (p : ℕ) :
    ((tensorComplexMap a f).f p).hom = f.hom.rTensor (grade R (KoszulFin.{u} n) p) :=
  ModuleCat.hom_whiskerRight f _

/-- The actual `Tor` of the coefficient module and the quotient is Koszul homology. -/
def torIsoTensorComplexHomology (a : Fin n → R) (ha : IsWeaklyRegular R (List.ofFn a))
    (M : ModuleCat.{u} R) (p : ℕ) :
    ((Tor (ModuleCat.{u} R) p).obj M).obj
        (ModuleCat.of R (R ⧸ Ideal.span (Set.range (finEquations a)))) ≅
      (tensorComplex a M).homology p :=
  (projectiveResolutionOfIsWeaklyRegular a ha).isoLeftDerivedObj (tensorLeft M) p

/-- The identification with Tor commutes with linear maps of the coefficient module. -/
@[reassoc]
theorem torIsoTensorComplexHomology_hom_naturality (a : Fin n → R)
    (ha : IsWeaklyRegular R (List.ofFn a)) {M N : ModuleCat.{u} R} (f : M ⟶ N) (p : ℕ) :
    ((Tor (ModuleCat.{u} R) p).map f).app
        (ModuleCat.of R (R ⧸ Ideal.span (Set.range (finEquations a)))) ≫
      (torIsoTensorComplexHomology a ha N p).hom =
    (torIsoTensorComplexHomology a ha M p).hom ≫
      HomologicalComplex.homologyMap (tensorComplexMap a f) p := by
  let P := projectiveResolutionOfIsWeaklyRegular a ha
  let α := (tensoringLeft (ModuleCat.{u} R)).map f
  have h := P.leftDerived_app_eq α p
  change (NatTrans.leftDerived α p).app _ ≫ (P.isoLeftDerivedObj (tensorLeft N) p).hom = _
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- A compatible map of Koszul resolutions induces the map in the quotient variable of Tor. -/
@[reassoc]
theorem torIsoTensorComplexHomology_hom_naturality_quotient {m : ℕ}
    (a : Fin n → R) (ha : IsWeaklyRegular R (List.ofFn a))
    (b : Fin m → R) (hb : IsWeaklyRegular R (List.ofFn b)) (M : ModuleCat.{u} R) (p : ℕ)
    (g : ModuleCat.of R (R ⧸ Ideal.span (Set.range (finEquations a))) ⟶
      ModuleCat.of R (R ⧸ Ideal.span (Set.range (finEquations b))))
    (φ : complex (finEquations a) ⟶ complex (finEquations b))
    (hφ : φ.f 0 ≫ ModuleCat.ofHom (augmentation (finEquations b)) =
      ModuleCat.ofHom (augmentation (finEquations a)) ≫ g) :
    ((Tor (ModuleCat.{u} R) p).obj M).map g ≫ (torIsoTensorComplexHomology b hb M p).hom =
    (torIsoTensorComplexHomology a ha M p).hom ≫
      HomologicalComplex.homologyMap ((tensorLeft M).mapHomologicalComplex (ComplexShape.down ℕ) |>.map φ) p := by
  exact ProjectiveResolution.isoLeftDerivedObj_hom_naturality g
    (projectiveResolutionOfIsWeaklyRegular a ha) (projectiveResolutionOfIsWeaklyRegular b hb) φ
    (by
      rw [projectiveResolutionOfIsWeaklyRegular_π_f_zero, projectiveResolutionOfIsWeaklyRegular_π_f_zero]
      exact hφ) (tensorLeft M) p

end QtSelection.Geometry.Koszul
