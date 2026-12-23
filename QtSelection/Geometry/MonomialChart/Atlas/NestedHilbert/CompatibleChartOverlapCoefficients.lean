import QtSelection.Geometry.Canonical.AffineOpenKaehler
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CompatibleChartOverlap

/-!
# Coefficient maps of a common affine nested Ferrers open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable (S : Type u) [CommRing S] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
  (D' : FerrersIndex.{u} n) (E' : FerrersIndex.{u} m)

local notation "R" => nestedChartRing S D E
local notation "R'" => nestedChartRing S D' E'
local notation "s" => nestedChartOverlapDeterminant S D E D' E'

/-- The affine overlap's ring in the coordinates of the first chart. -/
abbrev nestedChartOverlapRing := Localization.Away s

local notation "T" => nestedChartOverlapRing S D E D' E'

/-- The common coefficient ring is an algebra over the base. -/
abbrev nestedChartOverlapAlgebra : Algebra S T :=
  ((algebraMap R T).comp (algebraMap S R)).toAlgebra

attribute [local instance] nestedChartOverlapAlgebra

variable (hn : 0 < n) (hm : 0 < m)

local notation "j" => nestedChartToGlobal S D E hn hm
local notation "j'" => nestedChartToGlobal S D' E' hn hm
local notation "a" => Spec.algebraMap R T

local instance overlapFirst_isOpenImmersion : IsOpenImmersion a :=
  Scheme.isOpenImmersion_SpecMap_localizationAway («R» := CommRingCat.of R) s

private theorem overlapImage_subset : Set.range (a ≫ j) ⊆ Set.range (j') := by
  have h : (a).opensRange = (j) ⁻¹ᵁ (j').opensRange :=
    (Scheme.Hom.opensRange_localizationAway («R» := CommRingCat.of R) s).trans
      (nestedChart_preimage_opensRange S D E hn hm D' E').symm
  rintro _ ⟨x, rfl⟩
  have hx : a x ∈ (a).opensRange := ⟨x, rfl⟩
  rw [h] at hx
  exact hx

/-- The same affine overlap maps into its second Ferrers chart. -/
def nestedChartOverlapSecondInclusion : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R') :=
  IsOpenImmersion.lift j' (a ≫ j) (overlapImage_subset S D E D' E' hn hm)

local notation "b" => nestedChartOverlapSecondInclusion S D E D' E' hn hm

@[reassoc]
theorem nestedChartOverlapSecondInclusion_comp : b ≫ j' = a ≫ j :=
  IsOpenImmersion.lift_fac _ _ _

instance : IsOpenImmersion b := by
  let : IsOpenImmersion (b ≫ j') := by
    rw [nestedChartOverlapSecondInclusion_comp]
    infer_instance
  exact IsOpenImmersion.of_comp b j'

/-- The first coefficient map is the algebra of the localization. -/
def nestedChartOverlapFirstCoeffHom : CommRingAlgHom S R T :=
  { __ := algebraMap R T, commutes' := fun _ ↦ rfl }

/-- The second coefficient map is induced by the other open immersion and
preserves the structural maps to the common base. -/
def nestedChartOverlapSecondCoeffHom : CommRingAlgHom S R' T := by
  let u : CommRingCat.of R' ⟶ CommRingCat.of T := Spec.preimage b
  have hu : Spec.map u = b := Spec.map_preimage b
  let p := nestedHilbertToBase S n m
  have hj : j ≫ p = Spec.algebraMap S R := nestedChartToGlobal_over_base S D E hn hm
  have hj' : j' ≫ p = Spec.algebraMap S R' := nestedChartToGlobal_over_base S D' E' hn hm
  have hBase : b ≫ Spec.algebraMap S R' = Spec.algebraMap S T := by
    rw [← hj', ← Category.assoc, nestedChartOverlapSecondInclusion_comp, Category.assoc, hj]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have h := Spec.map_injective (show Spec.map (CommRingCat.ofHom (algebraMap S R') ≫ u) =
      Spec.map (CommRingCat.ofHom (algebraMap S T)) by rw [Spec.map_comp, hu]; exact hBase)
  exact { __ := u.hom, commutes' := fun s₀ ↦ congr($(h) s₀) }

theorem nestedChartOverlapSecondCoeffHom_specMap :
    Spec.map (CommRingCat.ofHom (nestedChartOverlapSecondCoeffHom S D E D' E' hn hm).toRingHom) = b :=
  Spec.map_preimage b

/-- Both coefficient maps in the common affine overlap are formally étale. -/
theorem nestedChartOverlapCoeffHom_formallyEtale :
    (nestedChartOverlapFirstCoeffHom S D E D' E').toRingHom.FormallyEtale ∧
      (nestedChartOverlapSecondCoeffHom S D E D' E' hn hm).toRingHom.FormallyEtale := by
  constructor
  · exact @Canonical.ringHomFormallyEtale_of_specMap_openImmersion R T _ _ (algebraMap R T)
      (overlapFirst_isOpenImmersion S D E D' E')
  · let v := nestedChartOverlapSecondCoeffHom S D E D' E' hn hm
    have hv : IsOpenImmersion (Spec.map (CommRingCat.ofHom v.toRingHom)) :=
      (congrArg (fun l ↦ IsOpenImmersion l) (nestedChartOverlapSecondCoeffHom_specMap S D E D' E' hn hm)).mpr
        (inferInstanceAs (IsOpenImmersion b))
    exact @Canonical.ringHomFormallyEtale_of_specMap_openImmersion R' T _ _ v.toRingHom hv

end QtSelection.Geometry.MonomialChart.Atlas
