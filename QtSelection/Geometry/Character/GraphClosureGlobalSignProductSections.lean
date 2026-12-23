import QtSelection.Geometry.Character.GraphClosureGlobalSignChartAction
import QtSelection.Geometry.Character.GraphClosureGlobalSignChartQuotient

/-!
# Structure base change on sections of the ordered input product
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Canonical
open QtSelection.Geometry.MonomialChart.Atlas
open QtSelection.Geometry.MonomialChart.Representable
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option backward.isDefEq.respectTransparency false

section BaseChange

variable {X Y X' Y' : Scheme.{u}} {p : Y ⟶ X} {j : X' ⟶ X}
  {q : Y' ⟶ X'} {g : Y' ⟶ Y}

private abbrev structureImage {A B : Scheme.{u}} (f : A ⟶ B) : B.Modules :=
  (Scheme.Modules.pushforward f).obj (SheafOfModules.unit A.ringCatSheaf)

/-- The ordinary structure base-change morphism evaluates the adjunction
unit on an original section by pulling back the underlying function. -/
theorem structurePushforwardBaseChangeMorphism_app_unit (comm : g ≫ p = q ≫ j)
    (U : X.Opens) (x : Γ(Y, p ⁻¹ᵁ U)) :
    (structurePushforwardBaseChangeMorphism comm).app (j ⁻¹ᵁ U)
      (schemeModulePullbackSectionHom j (structureImage p) U x) =
    g.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ (j ⁻¹ᵁ U)) (by
      change (q ≫ j) ⁻¹ᵁ U ≤ (g ≫ p) ⁻¹ᵁ U
      rw [comm]) x := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction j
  let M := structureImage p
  let N := structureImage q
  let f := structurePushforwardBaseChangeMorphism comm
  have h : A.unit.app M ≫ (Scheme.Modules.pushforward j).map f =
      structurePushforwardBaseChangeAdjoint comm :=
    (A.homEquiv_unit M N f).symm.trans (structurePushforwardBaseChangeMorphism_adjoint comm)
  have he := congrArg (fun k : M ⟶ (Scheme.Modules.pushforward j).obj N ↦ k.app U x) h
  change f.app (j ⁻¹ᵁ U) (schemeModulePullbackSectionHom j M U x) =
    (structurePushforwardBaseChangeAdjoint comm).app U x at he
  exact he.trans (structurePushforwardBaseChangeAdjoint_app comm U x)

end BaseChange

section Charts

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "T" => A ⊗[R] B
local notation "pairProjection" => pullback.fst (isospectralPairToHilbert K hn hm)
  (pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local instance graphInputProductCommRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

/-- The original first-factor projection in the affine ordered tensor chart. -/
@[reassoc]
theorem graphOrderedInputChart_toFirst :
    graphOrderedInputChart K D E L R hn hm h ≫
      (pairProjection ≫ pullback.fst (isospectralToBase K hn) (isospectralToBase K hm)) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : A →ₐ[R] T).toRingHom) ≫
      orderedGraphChartFiberPoint K D R hn :=
  (graphOrderedInputChart_toInput_assoc K D E L R hn hm h _).trans
    (affineOrderedInputPair_fst_spec K D E R hn hm)

/-- The original second-factor projection in the affine ordered tensor chart. -/
@[reassoc]
theorem graphOrderedInputChart_toSecond :
    graphOrderedInputChart K D E L R hn hm h ≫
      (pairProjection ≫ pullback.snd (isospectralToBase K hn) (isospectralToBase K hm)) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[R] T).toRingHom) ≫
      orderedGraphChartFiberPoint K E R hm :=
  (graphOrderedInputChart_toInput_assoc K D E L R hn hm h _).trans
    (affineOrderedInputPair_snd_spec K D E R hn hm)

end Charts

end QtSelection.Geometry.Character
