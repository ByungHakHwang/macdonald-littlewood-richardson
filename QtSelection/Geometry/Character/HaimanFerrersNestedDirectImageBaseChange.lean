import QtSelection.Geometry.Character.HaimanFerrersBaseChange
import QtSelection.Geometry.Cohomology.SchemeStructureGlobalSections
import QtSelection.Geometry.Canonical.StructurePushforwardBaseChangeTransitivity

/-!
# Structure direct image base change for the localized Haiman diagram
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.Canonical

open Cohomology

universe u

set_option backward.isDefEq.respectTransparency false

variable {X Y X' Y' : Scheme.{u}} {p : Y ⟶ X} {j : X' ⟶ X}
  {q : Y' ⟶ X'} {g : Y' ⟶ Y}

local notation "O[" Z "]" => structureModule Z

private theorem structurePushforwardBaseChangeAdjoint_scalar
    (h : g ≫ p = q ≫ j) (b : Γ(Y, ⊤)) :
    (Scheme.Modules.pushforward p).map (schemeModuleGlobalScalar (O[Y]) b) ≫
        structurePushforwardBaseChangeAdjoint h =
      structurePushforwardBaseChangeAdjoint h ≫ (Scheme.Modules.pushforward j).map
        ((Scheme.Modules.pushforward q).map (schemeModuleGlobalScalar (O[Y']) (g.appTop b))) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    ConcreteCategory.comp_apply, structurePushforwardBaseChangeAdjoint_app]
  let V := p ⁻¹ᵁ U
  let W := q ⁻¹ᵁ (j ⁻¹ᵁ U)
  let e : W ≤ g ⁻¹ᵁ V := (congrArg (fun f : Y' ⟶ X ↦ f ⁻¹ᵁ U) h).ge
  let F := g.appLE V W e
  let xV : Γ(Y, V) := x
  change F (Y.presheaf.map V.leTop.op b * xV) =
    Y'.presheaf.map W.leTop.op (g.appTop b) * F xV
  rw [map_mul]
  have hr : Y.presheaf.map V.leTop.op ≫ F = g.appTop ≫ Y'.presheaf.map W.leTop.op := by
    have hl := Scheme.Hom.map_appLE g e V.leTop.op
    have hh := Scheme.Hom.appLE_map g (U := ⊤) (V := g ⁻¹ᵁ ⊤) (V' := W) le_rfl W.leTop.op
    exact hl.trans (hh.symm.trans (congrArg (fun f : Γ(Y, ⊤) ⟶ Γ(Y', g ⁻¹ᵁ ⊤) ↦
      f ≫ Y'.presheaf.map W.leTop.op) (Scheme.Hom.appLE_eq_app g)))
  exact congrArg (fun a : Γ(Y', W) ↦ a * F xV)
    (congrArg (fun f : Γ(Y, ⊤) ⟶ Γ(Y', W) ↦ f b) hr)

/-- The canonical structure direct image comparison intertwines the pullback
of a source scalar with multiplication by the pulled-back scalar. -/
theorem structurePushforwardBaseChangeMorphism_scalar
    (h : g ≫ p = q ≫ j) (b : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback j).map ((Scheme.Modules.pushforward p).map
        (schemeModuleGlobalScalar (O[Y]) b)) ≫ structurePushforwardBaseChangeMorphism h =
      structurePushforwardBaseChangeMorphism h ≫
        (Scheme.Modules.pushforward q).map (schemeModuleGlobalScalar (O[Y']) (g.appTop b)) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction j
  let a := (Scheme.Modules.pushforward p).map (schemeModuleGlobalScalar (O[Y]) b)
  let c := (Scheme.Modules.pushforward q).map (schemeModuleGlobalScalar (O[Y']) (g.appTop b))
  let β := structurePushforwardBaseChangeMorphism h
  let τ := structurePushforwardBaseChangeAdjoint h
  have he : A.homEquiv _ _ β = τ := structurePushforwardBaseChangeMorphism_adjoint h
  apply (A.homEquiv _ _).injective
  exact (A.homEquiv_naturality_left a β).trans
    ((congrArg (fun t ↦ a ≫ t) he).trans ((structurePushforwardBaseChangeAdjoint_scalar h b).trans
      ((congrArg (fun t ↦ t ≫ (Scheme.Modules.pushforward j).map c) he.symm).trans
        (A.homEquiv_naturality_right β c).symm)))

end QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [Algebra (CoordinateRing K (ferrersWords E)) T]

local notation "A" => CoordinateRing K (ferrersWords E)
local notation "q₂" => isospectralToHilbert K (Nat.succ_pos (k + 1))
local notation "a" => orderedNestedFirstToNested K k
local notation "g" => orderedNestedFirstToLarge K k
local notation "p₂" => nestedHilbertSecondProjection K (k + 1) ((k + 1) + 1)
local notation "j" => ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
local notation "Z" => orderedNestedFirstScheme K k
local notation "Y'" => haimanFerrersOrdered K E T
local notation "O[" X "]" => structureModule X

private abbrev haimanFerrersBaseMap : Spec (CommRingCat.of T) ⟶ hilbertScheme K ((k + 1) + 1) :=
  Spec.algebraMap A T ≫ j

local notation "z" => haimanFerrersBaseMap K E T
local notation "β" => pullback.snd z p₂
local notation "γ" => pullback.snd z (g ≫ q₂)
local notation "p'" => haimanFerrersToOrdinary K E T

/-- Pulling the finite ordered direct image back to the localized ordinary
nested scheme gives the structure direct image from the localized ordered scheme. -/
def haimanFerrersNestedDirectImageBaseChangeIso :
    (Scheme.Modules.pullback (β)).obj ((Scheme.Modules.pushforward a).obj (O[Z])) ≅
      (Scheme.Modules.pushforward (p')).obj (O[Y']) :=
  structurePushforwardBaseChangeIso (haimanFerrersToOrdinary_isPullback K E T).flip

/-- The localized nested comparison respects the global coefficient action
pulled back along the ordered source map in the Haiman diagram. -/
theorem haimanFerrersNestedDirectImageBaseChangeIso_scalar (b : Γ(Z, ⊤)) :
    (Scheme.Modules.pullback (β)).map ((Scheme.Modules.pushforward a).map
        (schemeModuleGlobalScalar (O[Z]) b)) ≫ (haimanFerrersNestedDirectImageBaseChangeIso K E T).hom =
      (haimanFerrersNestedDirectImageBaseChangeIso K E T).hom ≫
        (Scheme.Modules.pushforward (p')).map (schemeModuleGlobalScalar (O[Y']) ((γ).appTop b)) :=
  structurePushforwardBaseChangeMorphism_scalar (haimanFerrersToOrdinary_isPullback K E T).flip.w b

end QtSelection.Geometry.Character
