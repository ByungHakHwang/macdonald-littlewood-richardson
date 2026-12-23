import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartAlgebraSections
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapSections

/-!
# Native algebra generators on the actual ordered overlap
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
local notation "R'" => nestedChartRing K D' E'
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "A'" => nestedOrderedChartTensorRing K D' E'
local notation "Z" => orderedNestedFirstScheme K k
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "p" => orderedNestedFirstToNested K k
local notation "P" => (Scheme.Modules.pushforward p).obj (SheafOfModules.unit (Z).ringCatSheaf)
local notation "V" => (j).opensRange ⊓ (j').opensRange
local notation "W" => p ⁻¹ᵁ (V)
local notation "d" => orderedNestedOverlapInclusion K k D E D' E'
local notation "f" => orderedNestedOverlapFirstCoeffOverSmaller K k D E D' E'
local notation "g" => orderedNestedOverlapSecondCoeffOverSmaller K k D E D' E'
local notation "f₀" => orderedChartFiberCoefficientHom K D R T (f)
local notation "g₀" => orderedChartFiberCoefficientHom K D' R' T (g)
local notation "H" => orderedNestedOverlapSmaller_classifying_eq K k D D' E E'
local notation "e" => orderedChartFiberOverlapEquiv K D D' hn T (H)
local notation "σ" => orderedNestedOverlapSectionIso K k D E D' E'
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra
  orderedNestedOverlapSecondSmallerAlgebra

theorem orderedOverlapImageEq {X Y : Scheme.{u}} (a : X ⟶ Y) [IsOpenImmersion a]
    (U : Y.Opens) (h : U ≤ a.opensRange) : a ''ᵁ a ⁻¹ᵁ U = U :=
  (a.image_preimage_eq_opensRange_inf U).trans (inf_eq_right.mpr h)

local notation "h₁" => orderedOverlapImageEq (j) (V) inf_le_left
local notation "h₂" => orderedOverlapImageEq (j') (V) inf_le_right

/-- A first-chart ordered algebra element as an actual section over the
ordinary Ferrers intersection. -/
def orderedNestedOverlapAlgebraGenerator_first (x : A) : Γ(P, V) :=
  (Z).presheaf.map (eqToHom (congrArg (fun U ↦ p ⁻¹ᵁ U) (h₁).symm)).op
    (orderedCanonicalDualChartAlgebraGenerator K k D E ((j) ⁻¹ᵁ (V)) x)

/-- A second-chart ordered algebra element as an actual section over the
ordinary Ferrers intersection. -/
def orderedNestedOverlapAlgebraGenerator_second (x : A') : Γ(P, V) :=
  (Z).presheaf.map (eqToHom (congrArg (fun U ↦ p ⁻¹ᵁ U) (h₂).symm)).op
    (orderedCanonicalDualChartAlgebraGenerator K k D' E' ((j') ⁻¹ᵁ (V)) x)

private theorem orderedOverlapAlgebraGenerator_transport
    {W' : (Z).Opens} (h : W' = W) (x : Γ(Z, W')) :
    (σ).hom ((Z).presheaf.map (eqToHom h.symm).op x) =
      (affineSpecOpenCoordinateIso d).hom ((Z).presheaf.map
        (eqToHom ((orderedNestedOverlapInclusion_opensRange K k D E D' E').trans h.symm)).op x) := by
  let s := (eqToHom h.symm).op
  let hd := orderedNestedOverlapInclusion_opensRange K k D E D' E'
  let t := (eqToHom hd).op
  let u := (eqToHom (hd.trans h.symm)).op
  change (affineSpecOpenCoordinateIso d).hom ((Z).presheaf.map t ((Z).presheaf.map s x)) = _
  have hst : s ≫ t = u := Subsingleton.elim _ _
  have hMaps : (Z).presheaf.map s ≫ (Z).presheaf.map t = (Z).presheaf.map u := by
    rw [← Functor.map_comp, hst]
  exact congrArg (affineSpecOpenCoordinateIso d).hom (congr($(hMaps) x))

/-- The first local generator has its expected coefficient in the actual
common ordered affine coordinates. -/
theorem orderedNestedOverlapAlgebraGenerator_first_eval (x : A) :
    (σ).hom (orderedNestedOverlapAlgebraGenerator_first K k D E D' E' x) = (f₀) x := by
  let h := congrArg (fun U ↦ p ⁻¹ᵁ U) (h₁)
  let hd := orderedNestedOverlapInclusion_opensRange K k D E D' E'
  refine (orderedOverlapAlgebraGenerator_transport K k D E D' E' h _).trans ?_
  exact orderedCanonicalDualChartAlgebraGenerator_affine_refinement K k D E
    ((j) ⁻¹ᵁ (V)) x d (CommRingCat.ofHom (f₀).toRingHom) rfl (hd.trans h.symm)

/-- The second local generator has its expected coefficient after the
ordered affine transition to the common first coordinates. -/
theorem orderedNestedOverlapAlgebraGenerator_second_eval (x : A') :
    (σ).hom (orderedNestedOverlapAlgebraGenerator_second K k D E D' E' x) = (e) ((g₀) x) := by
  let h := congrArg (fun U ↦ p ⁻¹ᵁ U) (h₂)
  let hd := orderedNestedOverlapInclusion_opensRange K k D E D' E'
  refine (orderedOverlapAlgebraGenerator_transport K k D E D' E' h _).trans ?_
  exact orderedCanonicalDualChartAlgebraGenerator_affine_refinement K k D' E'
    ((j') ⁻¹ᵁ (V)) x d (CommRingCat.ofHom ((e).toRingHom.comp (g₀).toRingHom))
    (orderedNestedOverlapInclusion_factor_secondMap K k D E D' E') (hd.trans h.symm)

end QtSelection.Geometry.MonomialChart.Atlas
