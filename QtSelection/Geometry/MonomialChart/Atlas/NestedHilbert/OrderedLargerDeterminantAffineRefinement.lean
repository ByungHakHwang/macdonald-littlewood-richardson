import QtSelection.Geometry.Canonical.AffineDeterminantPushforwardRefinement
import QtSelection.Geometry.Canonical.SchemeModuleSectionIdentities
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualChartCoordinates

/-!
# Actual target sections in a smaller ordered affine chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option maxRecDepth 3500
set_option maxHeartbeats 2200000

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "j" => nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
local notation "b" => Spec.algebraMap R A
local notation "p" => orderedNestedTensorChartBasePoint K k D E
local notation "F" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((p) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "H" => ModuleCat.of R (Module.Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (F).ideal)))
local notation "G" => orderedNestedLargerDeterminantDirectImage K k

-- The chart notations name `T`, `B` and `H'` before their binders. Without hygiene, these names
-- resolve at each use, and the notation commands do not elaborate the algebra binders.
set_option hygiene false
local notation "a" => Spec.algebraMap R T
local notation "q" => Spec.algebraMap A B
local notation "b'" => Spec.algebraMap T B
local notation "X'" => Spec (CommRingCat.of T)
local notation "U" => a ''ᵁ (⊤ : (X').Opens)
local notation "N" => ModuleCat.of B (B ⊗[T] H')
local notation "N₀" => (ModuleCat.restrictScalars (algebraMap T B)).obj (N)
local notation "coefficient[" x "]" => affineDeterminantTensorCoefficientEquiv R A T B H H' x
set_option hygiene true

variable (T B : Type u) [CommRing T] [CommRing B]
  [Algebra (nestedChartRing K D E) T]
  [Algebra (nestedOrderedChartTensorRing K D E) B]
  [Algebra T B] [Algebra (nestedChartRing K D E) B]
  [IsScalarTower (nestedChartRing K D E) (nestedOrderedChartTensorRing K D E) B]
  [IsScalarTower (nestedChartRing K D E) T B]
  (H' : ModuleCat.{u} T)

variable [IsOpenImmersion (Spec.algebraMap (nestedChartRing K D E) T)]
  [IsOpenImmersion (Spec.algebraMap (nestedOrderedChartTensorRing K D E) B)]

/-- The global sections of a module on a smaller affine chart, from coordinates `t` on the larger chart and
coordinates `g` of their restriction. The definition is sealed: clients use only its value on sections. -/
irreducible_def restrictedSectionIso {X₀ Y₀ : Scheme.{u}} (i : Spec (CommRingCat.of T) ⟶ X₀) [IsOpenImmersion i]
    (l : X₀ ⟶ Y₀) [IsOpenImmersion l] {M : Y₀.Modules} {M₀ : X₀.Modules} {M₁ : (X').Modules} {N₁ : ModuleCat.{u} T}
    (t : M.restrict l ≅ M₀) (g : M₀.restrict i ≅ M₁)
    (s : N₁ ≅ (moduleSpecΓFunctor («R» := CommRingCat.of T)).obj M₁) :
    (moduleSpecΓFunctor («R» := CommRingCat.of T)).obj (M.restrict (i ≫ l)) ≅ N₁ :=
  (moduleSpecΓFunctor («R» := CommRingCat.of T)).mapIso
    ((Scheme.Modules.restrictFunctorComp i l).app M ≪≫ (Scheme.Modules.restrictFunctor i).mapIso t ≪≫ g) ≪≫ s.symm

/-- The value of these coordinates at a section that `t` gives. -/
theorem restrictedSectionIso_hom {X₀ Y₀ : Scheme.{u}} (i : Spec (CommRingCat.of T) ⟶ X₀)
    [IsOpenImmersion i] (l : X₀ ⟶ Y₀) [IsOpenImmersion l] {M : Y₀.Modules} {M₀ : X₀.Modules}
    {M₁ : (X').Modules} {N₁ : ModuleCat.{u} T}
    {t : M.restrict l ≅ M₀} {g : M₀.restrict i ≅ M₁}
    {s : N₁ ≅ (moduleSpecΓFunctor («R» := CommRingCat.of T)).obj M₁}
    {w : Γ(M₀, i ''ᵁ ⊤)} {v : N₁} (hg : g.hom.app ⊤ w = s.hom v) :
    (restrictedSectionIso T i l t g s).hom (((Scheme.Modules.restrictFunctorComp i l).inv.app M).app ⊤
      (t.inv.app (i ''ᵁ ⊤) w)) = v := by
  rw [restrictedSectionIso_def]
  have he := schemeModuleIso_hom_app_inv_app ((Scheme.Modules.restrictFunctorComp i l).app M) ⊤
    (t.inv.app (i ''ᵁ ⊤) w)
  have ht := schemeModuleIso_hom_app_inv_app t (i ''ᵁ ⊤) w
  change s.inv (g.hom.app ⊤ (t.hom.app (i ''ᵁ ⊤)
    (((Scheme.Modules.restrictFunctorComp i l).app M).hom.app ⊤ _))) = v
  exact (congrArg s.inv ((congrArg (g.hom.app ⊤)
    ((congrArg (t.hom.app (i ''ᵁ ⊤)) he).trans ht)).trans hg)).trans
    (s.toLinearEquiv.symm_apply_apply _)

/-- The value at a family of sections on an equal open of the ambient scheme. -/
private theorem sectionIso_hom_presheaf_map {X₀ Y₀ : Scheme.{u}} (i : Spec (CommRingCat.of T) ⟶ X₀)
    [IsOpenImmersion i] (l : X₀ ⟶ Y₀) [IsOpenImmersion l] {M : Y₀.Modules} {N₁ : ModuleCat.{u} T}
    {r : (moduleSpecΓFunctor («R» := CommRingCat.of T)).obj (M.restrict (i ≫ l)) ≅ N₁}
    (s : ∀ V : X₀.Opens, Γ(M.restrict l, V)) {W : X₀.Opens} (hW : W = i ''ᵁ ⊤)
    (h : (i ≫ l) ''ᵁ (⊤ : (X').Opens) = l ''ᵁ W) {v : N₁}
    (hv : r.hom (((Scheme.Modules.restrictFunctorComp i l).inv.app M).app ⊤ (s (i ''ᵁ ⊤))) = v) :
    r.hom (M.presheaf.map (eqToHom h).op (s W)) = v := by
  subst hW
  exact hv

/-- The actual global sections after this affine restriction, as a
module over the smaller ordinary chart algebra. -/
def orderedLargerDeterminantAffineRefinementSectionIso (d : T ⊗[R] H ≃ₗ[T] H')
    (hc : (q) ≫ (b) = (b') ≫ (a)) (hr : (q).opensRange = (b) ⁻¹ᵁ (a).opensRange) :
    (moduleSpecΓFunctor («R» := CommRingCat.of T)).obj ((G).restrict (a ≫ j)) ≅ N₀ :=
  restrictedSectionIso T (a) (j) (orderedCanonicalDualTargetChartCoordinates K k D E)
    (affineDeterminantPushforwardRefinementIso R A T B H H' d hc hr)
    ((tilde.toTildeΓNatIso («R» := CommRingCat.of T)).app (N₀))

/-- The module of actual sections sends a native generator from the
original chart to the expected scalar-extended determinant tensor. -/
theorem orderedLargerDeterminantAffineRefinementSectionIso_hom_native
    (d : T ⊗[R] H ≃ₗ[T] H')
    (hc : (q) ≫ (b) = (b') ≫ (a)) (hr : (q).opensRange = (b) ⁻¹ᵁ (a).opensRange)
    (z : A ⊗[R] H) :
    (orderedLargerDeterminantAffineRefinementSectionIso K k D E T B H' d hc hr).hom
      (((Scheme.Modules.restrictFunctorComp (a) (j)).inv.app (G)).app ⊤
        ((orderedCanonicalDualTargetChartCoordinates K k D E).inv.app (U)
          (affineDeterminantPullbackGenerator R A H (U) z))) =
      (show N₀ from coefficient[d] ((1 : B) ⊗ₜ[A] z)) := by
  exact restrictedSectionIso_hom T (a) (j)
    (affineDeterminantPushforwardRefinementIso_hom_top_native R A T B H H' d hc hr z)

/-- The native section formula also applies when the refined open is
specified as an equal preimage open in the original chart. -/
theorem orderedLargerDeterminantAffineRefinementSectionIso_hom_nativeOn
    (d : T ⊗[R] H ≃ₗ[T] H')
    (hc : (q) ≫ (b) = (b') ≫ (a)) (hr : (q).opensRange = (b) ⁻¹ᵁ (a).opensRange)
    (U₁ : (Spec (CommRingCat.of R)).Opens) (hU : U₁ = (U))
    (hV : (a ≫ j) ''ᵁ (⊤ : (X').Opens) = (j) ''ᵁ U₁) (z : A ⊗[R] H) :
    (orderedLargerDeterminantAffineRefinementSectionIso K k D E T B H' d hc hr).hom
      ((G).presheaf.map (eqToHom hV).op
        ((orderedCanonicalDualTargetChartCoordinates K k D E).inv.app U₁
          (affineDeterminantPullbackGenerator R A H U₁ z))) =
      (show N₀ from coefficient[d] ((1 : B) ⊗ₜ[A] z)) := by
  have h := orderedLargerDeterminantAffineRefinementSectionIso_hom_native K k D E T B H' d hc hr z
  exact sectionIso_hom_presheaf_map T (a) (j)
    (fun V ↦ (orderedCanonicalDualTargetChartCoordinates K k D E).inv.app V
      (affineDeterminantPullbackGenerator R A H V z)) hU hV h

end QtSelection.Geometry.MonomialChart.Atlas
