import QtSelection.Geometry.Canonical.AffineDualPushforwardScalar
import QtSelection.Geometry.Canonical.TensorOpenRestrictionNaturality
import QtSelection.Geometry.Cohomology.SchemeModuleGlobalScalarRestriction
import QtSelection.Geometry.Canonical.SchemeModuleTwistedDualPullbackAction
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualGlobalDeterminant

/-!
# Restriction of the ordered coefficient action to nested Ferrers charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Cohomology Character Representable

universe u

set_option quotPrecheck false
set_option maxHeartbeats 350000

set_option hygiene false
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "Y" => Spec (CommRingCat.of A)
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "j" => nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
local notation "c" => orderedNestedTensorChartInclusion K k D E
local notation "b" => Spec.algebraMap R A
local notation "a" => orderedNestedFirstToNested K k
local notation "g" => orderedNestedFirstToLarge K k ≫ isospectralToHilbert K (Nat.succ_pos (k + 1))
local notation "L" => hilbertTautologicalDeterminantDualSheaf K ((k + 1) + 1)
local notation "G" => (Scheme.Modules.pullback (g)).obj (L)
local notation "O[" S "]" => SheafOfModules.unit (S).ringCatSheaf
local notation "P" => (Scheme.Modules.pushforward (a)).obj (O[Z])
local notation "M" => orderedNestedTwistedDualSheaf K k
local notation "F" => orderedNestedLargerDeterminantDirectImage K k
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

private theorem chartDualPostcomp_precomp {V : Scheme.{u}} {m n q : V.Modules}
    (u : m ⟶ m) (v : n ⟶ q) :
    schemeModuleInternalHomPrecomp («N» := n) u ≫ schemeModuleInternalHomPostcomp («M» := m) v =
      schemeModuleInternalHomPostcomp («M» := m) v ≫ schemeModuleInternalHomPrecomp («N» := q) u := by
  apply SheafOfModules.hom_ext
  rfl

private theorem chartConjugation_eq {C : Type*} [Category C] {W V : C}
    (e : W ≅ V) {x : W ⟶ W} {y : V ⟶ V} (h : x ≫ e.hom = e.hom ≫ y) :
    e.hom ≫ y ≫ e.inv = x := by
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

section GenericRestriction

variable {V U : Scheme.{u}} (ι : U ⟶ V) [IsOpenImmersion ι]
  (m w : V.Modules)

local notation "OV" => SheafOfModules.unit V.ringCatSheaf
local notation "OU" => SheafOfModules.unit U.ringCatSheaf
local notation "Res" => Scheme.Modules.restrictFunctor ι

/-- The twisted internal dual restricts to the twisted dual of the two
restricted modules. -/
def schemeModuleTwistedDualRestrictionIso :
    (Res).obj (schemeModuleTensor (schemeModuleInternalHom m (OV)) w) ≅
      schemeModuleTensor (schemeModuleInternalHom ((Res).obj m) (OU)) ((Res).obj w) :=
  schemeModuleTensorRestrictIso ι (schemeModuleInternalHom m (OV)) w ≪≫
    schemeModuleTensorCongrIso
      (schemeModuleInternalHomRestrictIso ι m (OV) ≪≫
        (schemeModuleInternalHomTargetFunctor ((Res).obj m)).mapIso
          (Scheme.Modules.restrictUnitIso ι)) (Iso.refl _)

/-- The actual twisted dual restriction comparison carries precomposition
to precomposition by the restricted endomorphism. -/
theorem schemeModuleTwistedDualRestrictionIso_precomp (p : m ⟶ m) :
    (Res).map (schemeModuleTwistedDualPrecomp w p) ≫ (schemeModuleTwistedDualRestrictionIso ι m w).hom =
      (schemeModuleTwistedDualRestrictionIso ι m w).hom ≫ schemeModuleTwistedDualPrecomp ((Res).obj w) ((Res).map p) := by
  let ξ := schemeModuleInternalHomPrecomp («N» := OV) p
  let η := schemeModuleInternalHomPrecomp («N» := OU) ((Res).map p)
  let Or := (Res).obj (OV)
  let zh := schemeModuleInternalHomRestrictIso ι m (OV)
  let zu := (schemeModuleInternalHomTargetFunctor ((Res).obj m)).mapIso (Scheme.Modules.restrictUnitIso ι)
  let eH := zh ≪≫ zu
  let eT := schemeModuleTensorRestrictIso ι (schemeModuleInternalHom m (OV)) w
  have hH₀ : (Res).map ξ ≫ zh.hom = zh.hom ≫
      schemeModuleInternalHomPrecomp («N» := Or) ((Res).map p) :=
    schemeModuleInternalHomRestrictMap_precomp ι m (OV) p
  have hH₁ : schemeModuleInternalHomPrecomp («N» := Or) ((Res).map p) ≫ zu.hom = zu.hom ≫ η :=
    chartDualPostcomp_precomp ((Res).map p) (Scheme.Modules.restrictUnitIso ι).hom
  have hH : (Res).map ξ ≫ eH.hom = eH.hom ≫ η := Canonical.scalarComparison_comp hH₀ hH₁
  let wr := (Res).obj w
  have hT : (Res).map (schemeModuleTensorMap ξ (𝟙 w)) ≫ eT.hom =
      eT.hom ≫ schemeModuleTensorMap ((Res).map ξ) (𝟙 wr) := by
    have h₀ := schemeModuleTensorRestrictIso_natural ι ξ (𝟙 w)
    have hId : (Res).map (𝟙 w) = 𝟙 wr := (Res).map_id w
    exact h₀.trans (congrArg (fun f : wr ⟶ wr ↦ eT.hom ≫ schemeModuleTensorMap ((Res).map ξ) f) hId)
  have hL := Canonical.tensorCongr_left_natural (W := wr) eH ((Res).map ξ) η hH
  exact Canonical.scalarComparison_comp hT hL

end GenericRestriction

/-- Multiplication by an ordered coefficient on the restriction of the
finite structure module is intrinsic to the ordered affine chart. -/
def orderedNestedChartStructureScalar (r : A) : (P).restrict (j) ⟶ (P).restrict (j) :=
  let e := orderedNestedTensorChartPushforwardUnitIso K k D E
  e.hom ≫ affinePushforwardScalar R A (O[Y]) r ≫ e.inv

/-- The ordered chart coefficient acts by multiplication on the determinant
line on the actual ordered chart, and thus on its direct image. -/
def orderedNestedCanonicalDualChartTargetScalar (r : A) : (F).restrict (j) ⟶ (F).restrict (j) :=
  let e := orderedNestedTensorChartPushforwardRestrictIso K k D E (G)
  e.hom ≫ affinePushforwardScalar R A ((G).restrict (c)) r ≫ e.inv

/-- The coefficient of an inherited ordered function in the affine ordered chart. -/
abbrev orderedNestedChartScalarCoordinate (r : Γ(Z, ⊤)) : A :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).hom ((c).appTop r)

private theorem orderedNestedTensorChartPushforwardRestrictIso_globalScalar
    (m : (Z).Modules) (r : Γ(Z, ⊤)) :
    (Scheme.Modules.restrictFunctor (j)).map ((Scheme.Modules.pushforward (a)).map
        (schemeModuleGlobalScalar m r)) ≫
      (orderedNestedTensorChartPushforwardRestrictIso K k D E m).hom =
    (orderedNestedTensorChartPushforwardRestrictIso K k D E m).hom ≫
      affinePushforwardScalar R A (m.restrict (c)) (orderedNestedChartScalarCoordinate K k D E r) := by
  let e := orderedNestedTensorChartPushforwardRestrictIso K k D E m
  let ψ := schemeModuleGlobalScalar m r
  let Rc := Scheme.Modules.restrictFunctor (c)
  let Q := Scheme.Modules.pushforward (b)
  have hmap : (Scheme.Modules.restrictFunctor (j)).map ((Scheme.Modules.pushforward (a)).map ψ) ≫
      e.hom = e.hom ≫ Q.map (Rc.map ψ) :=
    orderedNestedTensorChartPushforwardRestrictIso_naturality K k D E ψ
  let γ := Scheme.ΓSpecIso (CommRingCat.of A)
  have hγ : γ.inv (orderedNestedChartScalarCoordinate K k D E r) = (c).appTop r :=
    congrArg (fun f : Γ(Y, ⊤) ⟶ Γ(Y, ⊤) ↦ f ((c).appTop r)) γ.hom_inv_id
  have hψ : Rc.map ψ = schemeModuleGlobalScalar (m.restrict (c)) (γ.inv (orderedNestedChartScalarCoordinate K k D E r)) :=
    (schemeModuleGlobalScalar_restrict (c) m r).trans
      (congrArg (schemeModuleGlobalScalar (m.restrict (c))) hγ.symm)
  exact hmap.trans (congrArg (fun f : m.restrict (c) ⟶ m.restrict (c) ↦ e.hom ≫ Q.map f) hψ)

/-- The ordered chart action on the finite structure direct image is the
restriction of multiplication by an inherited global ordered function. -/
theorem orderedNestedChartStructureScalar_restrict_global (r : Γ(Z, ⊤)) :
    orderedNestedChartStructureScalar K k D E (orderedNestedChartScalarCoordinate K k D E r) =
      (Scheme.Modules.restrictFunctor (j)).map ((Scheme.Modules.pushforward (a)).map
        (schemeModuleGlobalScalar (O[Z]) r)) :=
  chartConjugation_eq (orderedNestedTensorChartPushforwardUnitIso K k D E)
    (Canonical.scalarComparison_comp_mapIso rfl
      (orderedNestedTensorChartPushforwardRestrictIso_globalScalar K k D E (O[Z]) r)
      (affinePushforwardScalar_naturality R A (Scheme.Modules.restrictUnitIso (c)).hom _))

/-- Multiplication by an inherited ordered function on the actual larger
determinant direct image restricts to the determinant chart action. -/
theorem orderedNestedCanonicalDualChartTargetScalar_restrict_global (r : Γ(Z, ⊤)) :
    orderedNestedCanonicalDualChartTargetScalar K k D E (orderedNestedChartScalarCoordinate K k D E r) =
      (Scheme.Modules.restrictFunctor (j)).map ((Scheme.Modules.pushforward (a)).map
        (schemeModuleGlobalScalar (G) r)) := by
  let e := orderedNestedTensorChartPushforwardRestrictIso K k D E (G)
  exact chartConjugation_eq e (orderedNestedTensorChartPushforwardRestrictIso_globalScalar K k D E (G) r)

end QtSelection.Geometry.MonomialChart.Atlas
