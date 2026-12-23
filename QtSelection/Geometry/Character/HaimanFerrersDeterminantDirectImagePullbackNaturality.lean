import QtSelection.Geometry.Character.HaimanFerrersDeterminantDirectImagePullback
import QtSelection.Geometry.Cohomology.SchemeModuleGlobalScalarRestriction

/-!
# Scalar naturality of the localized larger determinant direct image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false

private theorem naturalIsoTransport_intertwines {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) {M N : C} (f : M ⟶ M) (g : N ⟶ N)
    (i : G.obj M ≅ G.obj N) (h : G.map f ≫ i.hom = i.hom ≫ G.map g) :
    F.map f ≫ (e.app M ≪≫ i ≪≫ (e.app N).symm).hom =
      (e.app M ≪≫ i ≪≫ (e.app N).symm).hom ≫ F.map g := by
  simpa only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc] using
    (((CommSq.mk (e.hom.naturality f)).vert_comp (CommSq.mk h)).vert_comp
      (CommSq.mk (e.inv.naturality g))).w

private theorem mapIso_intertwines {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {M N : C} (e : M ≅ N) (f : M ⟶ M) (g : N ⟶ N)
    (h : f ≫ e.hom = e.hom ≫ g) :
    F.map f ≫ (F.mapIso e).hom = (F.mapIso e).hom ≫ F.map g :=
  (F.map_comp _ _).symm.trans ((F.congr_map h).trans (F.map_comp _ _))

private theorem compIso_intertwines {C : Type*} [Category C]
    {X Y Z : C} (e : X ≅ Y) (e' : Y ≅ Z) (a : X ⟶ X) (b : Y ⟶ Y) (c : Z ⟶ Z)
    (he : a ≫ e.hom = e.hom ≫ b) (he' : b ≫ e'.hom = e'.hom ≫ c) :
    a ≫ (e ≪≫ e').hom = (e ≪≫ e').hom ≫ c :=
  ((CommSq.mk he).vert_comp (CommSq.mk he')).w

private theorem pushforwardRestrictTransport_scalar {X Y : Scheme.{u}} (p : Y ⟶ X) (U : X.Opens)
    (M N : Y.Modules) (e : M.restrict (p ⁻¹ᵁ U).ι ≅ N.restrict (p ⁻¹ᵁ U).ι) (b : Γ(Y, ⊤)) :
    (Scheme.Modules.restrictFunctor U.ι).map ((Scheme.Modules.pushforward p).map
        (schemeModuleGlobalScalar M b)) ≫
      ((pushforwardRestrictIso p U).app M ≪≫ (Scheme.Modules.pushforward (p ∣_ U)).mapIso e ≪≫
        (pushforwardRestrictIso p U).symm.app N).hom =
    ((pushforwardRestrictIso p U).app M ≪≫ (Scheme.Modules.pushforward (p ∣_ U)).mapIso e ≪≫
      (pushforwardRestrictIso p U).symm.app N).hom ≫
        (Scheme.Modules.restrictFunctor U.ι).map ((Scheme.Modules.pushforward p).map
          (schemeModuleGlobalScalar N b)) := by
  let F := Scheme.Modules.pushforward (p ∣_ U)
  let v := (p ⁻¹ᵁ U).ι
  let I := Scheme.Modules.restrictFunctor v
  let f := schemeModuleGlobalScalar M b
  let g := schemeModuleGlobalScalar N b
  have hf := schemeModuleGlobalScalar_restrict v M b
  have hg := schemeModuleGlobalScalar_restrict v N b
  have h : I.map f ≫ e.hom = e.hom ≫ I.map g :=
    (congrArg (fun u ↦ u ≫ e.hom) hf).trans ((schemeModuleGlobalScalar_naturality e.hom (v.appTop b)).symm.trans
      (congrArg (fun u ↦ e.hom ≫ u) hg.symm))
  exact naturalIsoTransport_intertwines (pushforwardRestrictIso p U) f g (F.mapIso e)
    (mapIso_intertwines F e (I.map f) (I.map g) h)

private theorem transportRestrictedPushforwardScalar {X Y X' : Scheme.{u}} (p : Y ⟶ X)
    (U : X.Opens) (F : U.toScheme.Modules ⥤ X'.Modules) (B : X.Modules ⥤ X'.Modules)
    (e : B ≅ Scheme.Modules.restrictFunctor U.ι ⋙ F) (M N : Y.Modules)
    (v : M.restrict (p ⁻¹ᵁ U).ι ≅ N.restrict (p ⁻¹ᵁ U).ι) (b : Γ(Y, ⊤))
    {Q : X'.Modules} (c : B.obj ((Scheme.Modules.pushforward p).obj N) ≅ Q) (f : Q ⟶ Q)
    (hc : B.map ((Scheme.Modules.pushforward p).map (schemeModuleGlobalScalar N b)) ≫ c.hom =
      c.hom ≫ f) :
    B.map ((Scheme.Modules.pushforward p).map (schemeModuleGlobalScalar M b)) ≫
        (pullbackOpenPushforwardComparisonIso p U B F e M N v c).hom =
      (pullbackOpenPushforwardComparisonIso p U B F e M N v c).hom ≫ f := by
  let P := Scheme.Modules.pushforward p
  let I := Scheme.Modules.restrictFunctor U.ι
  let a := P.map (schemeModuleGlobalScalar M b)
  let a' := P.map (schemeModuleGlobalScalar N b)
  let pU := pushforwardRestrictIso p U
  let r := pU.app M ≪≫ (Scheme.Modules.pushforward (p ∣_ U)).mapIso v ≪≫ pU.symm.app N
  let d := e.app (P.obj M) ≪≫ F.mapIso r ≪≫ (e.app (P.obj N)).symm
  have hr := pushforwardRestrictTransport_scalar p U M N v b
  have hF := mapIso_intertwines F r (I.map a) (I.map a') hr
  have h := naturalIsoTransport_intertwines e a a' (F.mapIso r) hF
  exact compIso_intertwines d c (B.map a) (B.map a') f h hc

private def pullbackOpenPushforwardScalarComparison {X Y X' : Scheme.{u}} (p : Y ⟶ X)
    (U : X.Opens) (B : X.Modules ⥤ X'.Modules) (F : U.toScheme.Modules ⥤ X'.Modules)
    (e : B ≅ Scheme.Modules.restrictFunctor U.ι ⋙ F) (M N : Y.Modules)
    (v : M.restrict (p ⁻¹ᵁ U).ι ≅ N.restrict (p ⁻¹ᵁ U).ι)
    {Q : X'.Modules} (c : B.obj ((Scheme.Modules.pushforward p).obj N) ≅ Q)
    (f : Γ(Y, ⊤) → (Q ⟶ Q))
    (hc : ∀ b, B.map ((Scheme.Modules.pushforward p).map (schemeModuleGlobalScalar N b)) ≫ c.hom =
      c.hom ≫ f b) :
    {d : B.obj ((Scheme.Modules.pushforward p).obj M) ≅ Q //
      ∀ b, B.map ((Scheme.Modules.pushforward p).map (schemeModuleGlobalScalar M b)) ≫ d.hom =
        d.hom ≫ f b} :=
  ⟨pullbackOpenPushforwardComparisonIso p U B F e M N v c,
    fun b ↦ transportRestrictedPushforwardScalar p U F B e M N v b c (f b) (hc b)⟩

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))

local notation "A" => CoordinateRing K (ferrersWords E)
local notation "a" => orderedNestedFirstToNested K k
local notation "g" => orderedNestedFirstToLarge K k ≫ isospectralToHilbert K (Nat.succ_pos (k + 1))
local notation "s" => nestedHilbertSecondProjection K (k + 1) ((k + 1) + 1)
local notation "j" => ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
local notation "Z" => orderedNestedFirstScheme K k
local notation "U" => ferrersLargerNestedOpen K E
local notation "V" => a ⁻¹ᵁ (U)
local notation "L" => hilbertTautologicalDeterminantDualSheaf K ((k + 1) + 1)
local notation "G" => (Scheme.Modules.pullback (g)).obj L
local notation "O" => structureModule Z
local notation "P" => Scheme.Modules.pushforward a

variable (T : Type u) [CommRing T] [Algebra (CoordinateRing K (ferrersWords E)) T]

local notation "z" => Spec.algebraMap A T ≫ j
local notation "β" => pullback.snd (z) (s)
local notation "γ" => pullback.snd (z) (g)
local notation "Y'" => haimanFerrersOrdered K E T
local notation "p'" => haimanFerrersToOrdinary K E T

local notation "B" => Scheme.Modules.pullback (β)
local notation "Q" => Scheme.Modules.pushforward (p')
local notation "F" => (Q).obj (structureModule Y')
local notation "aG" b => (P).map (schemeModuleGlobalScalar (G) b)
local notation "aO" b => (Q).map (schemeModuleGlobalScalar (structureModule Y') ((γ).appTop b))

private def haimanFerrersNestedDeterminantDirectImagePullbackScalarComparison :
    {d : (B).obj ((P).obj (G)) ≅ (F) //
      ∀ b : Γ(Z, ⊤), (B).map (aG b) ≫ d.hom = d.hom ≫ (aO b)} :=
  pullbackOpenPushforwardScalarComparison a U (Scheme.Modules.pullback (β))
    (Scheme.Modules.pullback (haimanFerrersOrdinaryToLargerFerrersOpen K E T))
    (haimanFerrersOrdinaryPullbackFerrersOpenIso K E T)
    (G) (O) (orderedFerrersOpenLargerDeterminantTrivialization K E ≪≫ (Scheme.Modules.restrictUnitIso (V).ι).symm)
    (haimanFerrersNestedDirectImageBaseChangeIso K E T)
    (fun b ↦ (Scheme.Modules.pushforward (p')).map
      (schemeModuleGlobalScalar (structureModule Y') ((γ).appTop b)))
    (haimanFerrersNestedDirectImageBaseChangeIso_scalar K E T)

/-- The determinant direct-image comparison with its ordered scalar action. -/
def haimanFerrersNestedDeterminantDirectImagePullbackScalarIso :
    (B).obj ((P).obj (G)) ≅ (F) :=
  (haimanFerrersNestedDeterminantDirectImagePullbackScalarComparison K E T).1

/-- The determinant direct-image identification commutes with the original
ordered coefficient action. -/
theorem haimanFerrersNestedDeterminantDirectImagePullbackScalarIso_hom_scalar (b : Γ(Z, ⊤)) :
    (B).map (aG b) ≫ (haimanFerrersNestedDeterminantDirectImagePullbackScalarIso K E T).hom =
      (haimanFerrersNestedDeterminantDirectImagePullbackScalarIso K E T).hom ≫ (aO b) :=
  (haimanFerrersNestedDeterminantDirectImagePullbackScalarComparison K E T).2 b

end QtSelection.Geometry.Character
