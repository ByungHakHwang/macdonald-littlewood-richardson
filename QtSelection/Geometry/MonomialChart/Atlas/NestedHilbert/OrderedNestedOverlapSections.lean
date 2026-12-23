import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CompatibleChartOverlapSections
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapOpen

/-!
# Actual regular functions on the common ordered affine open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
local notation "R'" => nestedChartRing K D' E'
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "Z" => orderedNestedFirstScheme K k
local notation "A₁" => orderedChartFiberRing K D T
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "c" => orderedNestedTensorChartInclusion K k D E
local notation "c'" => orderedNestedTensorChartInclusion K k D' E'
local notation "p" => orderedNestedFirstToNested K k
local notation "U" => (j).opensRange ⊓ (j').opensRange
local notation "W" => p ⁻¹ᵁ (U)
local notation "d" => orderedNestedOverlapInclusion K k D E D' E'
local notation "f" => orderedNestedOverlapFirstCoeffOverSmaller K k D E D' E'
local notation "g" => orderedNestedOverlapSecondCoeffOverSmaller K k D E D' E'
local notation "f₀" => orderedChartFiberCoefficientHom K D R T (f)
local notation "g₀" => orderedChartFiberCoefficientHom K D' R' T (g)
local notation "H" => orderedNestedOverlapSmaller_classifying_eq K k D D' E E'
local notation "e" => orderedChartFiberOverlapEquiv K D D' hn T (H)
local notation "v₁" => CommRingCat.ofHom (f₀).toRingHom
local notation "v₂" => CommRingCat.ofHom ((e).toRingHom.comp (g₀).toRingHom)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra
  orderedNestedOverlapSecondSmallerAlgebra

/-- The restriction from the second ordered chart uses its coefficient
homomorphism followed by the common affine transition. -/
theorem orderedNestedOverlapInclusion_factor_secondMap : d = Spec.map v₂ ≫ c' := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact orderedNestedOverlapInclusion_factor_second K k D E D' E'

/-- Regular functions on the actual ordered inverse image of the affine
intersection identify with the common ordered coefficient algebra. -/
def orderedNestedOverlapSectionIso : Γ(Z, W) ≅ CommRingCat.of A₁ :=
  (Z).presheaf.mapIso (eqToIso (orderedNestedOverlapInclusion_opensRange K k D E D' E')).op ≪≫
    affineSpecOpenCoordinateIso d

private theorem orderedOverlapSectionIso_restrict {B : Type u} [CommRing B]
    (b : Spec (CommRingCat.of B) ⟶ Z) [IsOpenImmersion b]
    (v : CommRingCat.of B ⟶ CommRingCat.of A₁) (hb : d = Spec.map v ≫ b)
    (h : W ≤ b.opensRange) :
    (Z).presheaf.map (homOfLE h).op ≫ (orderedNestedOverlapSectionIso K k D E D' E').hom =
      (affineSpecOpenCoordinateIso b).hom ≫ v := by
  let hr := orderedNestedOverlapInclusion_opensRange K k D E D' E'
  let τ := (eqToHom hr).op
  let ρ := (homOfLE (affineSpecOpen_le_of_factor b d v hb)).op
  have hp : (homOfLE h).op ≫ τ = ρ := Subsingleton.elim _ _
  let xd := (affineSpecOpenCoordinateIso d).hom
  have he := affineSpecOpenCoordinateIso_restrict b d v hb
  have hc := congrArg (fun m ↦ (Z).presheaf.map m ≫ xd) hp
  rw [Functor.map_comp, Category.assoc] at hc
  exact hc.trans he

/-- On the first chart, restriction to the actual common ordered open is
the first coefficient homomorphism. -/
theorem orderedNestedOverlapSectionIso_restrict_first :
    (Z).presheaf.map (homOfLE (show W ≤ (c).opensRange from
      (orderedNestedTensorChartInclusion_opensRange K k D E).symm ▸ (p).preimage_mono inf_le_left)).op ≫
        (orderedNestedOverlapSectionIso K k D E D' E').hom =
      (affineSpecOpenCoordinateIso (c)).hom ≫ v₁ :=
  orderedOverlapSectionIso_restrict K k D E D' E' (c) v₁ rfl _

end QtSelection.Geometry.MonomialChart.Atlas
