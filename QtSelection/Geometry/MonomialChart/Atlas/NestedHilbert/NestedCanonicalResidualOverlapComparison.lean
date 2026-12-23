import QtSelection.Geometry.Canonical.SchemeModuleSectionIdentities
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartResidualActualCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualSectionNativeComparison

/-!
# Canonical section comparison for two affine Ferrers refinements
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1700000

set_option quotPrecheck false
set_option hygiene false
local notation "N" => nestedHilbertScheme S n (n + 1)
local notation "ω" => nestedHilbertCanonicalSheaf S n
local notation "q₁" => Spec.map (CommRingCat.ofHom f.toRingHom) ≫ nestedChartToGlobal S D E hn (Nat.succ_pos n)
local notation "q₂" => Spec.map (CommRingCat.ofHom g.toRingHom) ≫ nestedChartToGlobal S D' E' hn (Nat.succ_pos n)
local notation "h₁" => nestedResidualRefinement_overBase S D E hn f
local notation "h₂" => nestedResidualRefinement_overBase S D' E' hn g
local notation "L" => nestedChartResidualModuleAt S T (q₁)
local notation "e₁" => chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf
local notation "e₂" => chartAffineOpenCanonicalActualEquiv S D' E' hDE' ix' hs' hn g hg
set_option hygiene true

variable (S T : Type u) [CommRing S] [Algebra ℚ S] [CommRing T] [Algebra S T] {n : ℕ}

variable (hn : 0 < n)
  (D D' : FerrersIndex.{u} n) (E E' : FerrersIndex.{u} (n + 1))
  (f : nestedChartRing S D E →ₐ[S] T) (g : nestedChartRing S D' E' →ₐ[S] T)

variable [hfOpen : IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))]
  [hgOpen : IsOpenImmersion (Spec.map (CommRingCat.ofHom g.toRingHom))]
  (hf : f.toRingHom.FormallyEtale) (hg : g.toRingHom.FormallyEtale)

omit [Algebra ℚ S] in
private theorem canonicalResidualFirstRefinement_isOpenImmersion : IsOpenImmersion (q₁) :=
  @IsOpenImmersion.comp _ _ _ (Spec.map (CommRingCat.ofHom f.toRingHom))
    (nestedChartToGlobal S D E hn (Nat.succ_pos n)) hfOpen
    (nestedChartToGlobal_isOpenImmersion S D E hn (Nat.succ_pos n))

omit [Algebra ℚ S] in
private theorem canonicalResidualSecondRefinement_isOpenImmersion : IsOpenImmersion (q₂) :=
  @IsOpenImmersion.comp _ _ _ (Spec.map (CommRingCat.ofHom g.toRingHom))
    (nestedChartToGlobal S D' E' hn (Nat.succ_pos n)) hgOpen
    (nestedChartToGlobal_isOpenImmersion S D' E' hn (Nat.succ_pos n))

local notation "o₁" => canonicalResidualFirstRefinement_isOpenImmersion S T (n := n) hn D E f (hfOpen := hfOpen)
local notation "o₂" => canonicalResidualSecondRefinement_isOpenImmersion S T (n := n) hn D' E' g (hgOpen := hgOpen)

variable (hDE : D.down.val.cells ⊆ E.down.val.cells) (hDE' : D'.down.val.cells ⊆ E'.down.val.cells)
  (ix ix' : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i, ferrersWords E (ix (some i)) = ferrersWords D i)
  (hs' : ∀ i, ferrersWords E' (ix' (some i)) = ferrersWords D' i)

/-- For two presentations classifying the same ordinary nested family,
canonical sections have equal values on corresponding residual vectors. -/
theorem nestedCanonicalResidualSectionIsoViaEqualPoint_hom_same_value_on_charts
    (q₀ : Spec (CommRingCat.of T) ⟶ (N)) [hq₀Open : IsOpenImmersion q₀]
    (h₀₁ : q₀ = q₁) (h₁₂ : q₁ = q₂)
    (V : (N).Opens) (hV₀ : q₀.opensRange = V) (hV₁ : @Scheme.Hom.opensRange _ _ (q₁) (o₁) = V)
    (hV₂ : @Scheme.Hom.opensRange _ _ (q₂) (o₂) = V)
    (x : Γ(ω, V)) (y : L) :
    (show Dual T (L) from
      (@nestedCanonicalResidualSectionIsoViaEqualPoint S T _ _ _ n q₀ (q₁)
        hq₀Open (o₁) h₀₁ (h₁) (e₁) V hV₀ hV₁).hom.hom x) y =
      @nestedCanonicalResidualAffineSection_rightValue S T _ _ _ n (q₁) (q₂)
        (o₂) (h₂) h₁₂ (e₂) V hV₂ x y := by
  have h := @nestedCanonicalResidualSectionIsoViaEqualPoint_hom_same_value S T _ _ _ n q₀ (q₁) (q₂)
    hq₀Open (o₁) (o₂) h₀₁ h₁₂
    (h₁) (h₂) (e₁) (e₂) V hV₀ hV₁ hV₂
    (chartAffineOpenCanonicalActualEquiv_overlap hn D D' E E' hDE hDE' ix ix' hs hs' f g hf hg h₁₂) x y
  exact (congrArg (fun a ↦ (show Dual T (L) from a) y)
    (Canonical.moduleIso_hom_hom_apply (@nestedCanonicalResidualSectionIsoViaEqualPoint S T _ _ _ n q₀ (q₁)
      hq₀Open (o₁) h₀₁ (h₁) (e₁) V hV₀ hV₁) x)).trans h

end QtSelection.Geometry.MonomialChart.Atlas
