import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalNativeOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CompatibleChartOverlapAffine
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineRestriction

/-!
# Coefficient restrictions on the actual affine chart intersection
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option quotPrecheck false

variable (K : Type u) [CommRing K] {n : ℕ} (hn : 0 < n) {m : ℕ} [NeZero m]
  (D D' : FerrersIndex.{u} n) (E E' : FerrersIndex.{u} m)

local notation "hm" => Nat.pos_of_neZero m
local notation "X" => nestedHilbertScheme K n m
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "f" => nestedChartOverlapFirstCoeffHom K D E D' E'
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "a" => Spec.algebraMap (nestedChartRing K D E) T
local notation "k" => a ≫ j
local notation "U" => (j).opensRange ⊓ (j').opensRange

attribute [local instance] nestedChartOverlapAlgebra

local instance compatibleOverlapSmallerChart_isOpenImmersion : IsOpenImmersion a :=
  Scheme.isOpenImmersion_SpecMap_localizationAway («R» := CommRingCat.of (nestedChartRing K D E))
    (nestedChartOverlapDeterminant K D E D' E')

/-- Sections on the actual affine intersection identify with its native
coefficient localization. -/
def nestedChartOverlapSectionIso : Γ(X, U) ≅ CommRingCat.of T :=
  (X).presheaf.mapIso (eqToIso (nestedChartOverlap_opensRange K D E D' E' hn hm)).op ≪≫
    affineSpecOpenCoordinateIso (k)

private theorem nestedChartOverlapSectionIso_restrict {C : Type u} [CommRing C]
    (ι : Spec (CommRingCat.of C) ⟶ X) [IsOpenImmersion ι]
    (v : CommRingCat.of C ⟶ CommRingCat.of T) (h : k = Spec.map v ≫ ι)
    (hLe : U ≤ ι.opensRange) :
    (X).presheaf.map (homOfLE hLe).op ≫ (nestedChartOverlapSectionIso K hn D D' E E').hom =
      (affineSpecOpenCoordinateIso ι).hom ≫ v := by
  let hr := nestedChartOverlap_opensRange K D E D' E' hn hm
  let t := (eqToHom hr).op
  let r := (homOfLE (affineSpecOpen_le_of_factor ι (k) v h)).op
  have hPath : (homOfLE hLe).op ≫ t = r := Subsingleton.elim _ _
  let e := (affineSpecOpenCoordinateIso (k)).hom
  have hE : (X).presheaf.map r ≫ e = (affineSpecOpenCoordinateIso ι).hom ≫ v :=
    affineSpecOpenCoordinateIso_restrict ι (k) v h
  have hd := congrArg (fun l ↦ (X).presheaf.map l ≫ e) hPath
  rw [Functor.map_comp, Category.assoc] at hd
  exact hd.trans hE

/-- The actual restriction from the first chart uses its coefficient algebra map. -/
theorem nestedChartOverlapSectionIso_restrict_first :
    (X).presheaf.map (homOfLE (inf_le_left : U ≤ (j).opensRange)).op ≫
        (nestedChartOverlapSectionIso K hn D D' E E').hom =
      (affineSpecOpenCoordinateIso (j)).hom ≫ CommRingCat.ofHom (f).toRingHom :=
  nestedChartOverlapSectionIso_restrict K hn D D' E E' (j) _ rfl inf_le_left

end QtSelection.Geometry.MonomialChart.Atlas
