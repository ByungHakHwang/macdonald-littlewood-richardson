import QtSelection.Geometry.Character.HaimanFerrersDeterminantTrivialization
import QtSelection.Geometry.Character.HaimanFerrersNestedDirectImageBaseChange

/-!
# The old determinant direct image on the localized ordinary nested scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1500000

/-- Transport an isomorphism of restricted direct images through the
factorization of inverse image and a comparison of the second direct image. -/
def pullbackOpenPushforwardComparisonIso {X Y X' : Scheme.{u}} (p : Y ⟶ X)
    (U : X.Opens) (B : X.Modules ⥤ X'.Modules) (F : U.toScheme.Modules ⥤ X'.Modules)
    (e : B ≅ Scheme.Modules.restrictFunctor U.ι ⋙ F) (M N : Y.Modules)
    (v : M.restrict (p ⁻¹ᵁ U).ι ≅ N.restrict (p ⁻¹ᵁ U).ι)
    {Q : X'.Modules} (c : B.obj ((Scheme.Modules.pushforward p).obj N) ≅ Q) :
    B.obj ((Scheme.Modules.pushforward p).obj M) ≅ Q :=
  let P := Scheme.Modules.pushforward p
  let pU := pushforwardRestrictIso p U
  let r := pU.app M ≪≫ (Scheme.Modules.pushforward (p ∣_ U)).mapIso v ≪≫ pU.symm.app N
  (e.app (P.obj M) ≪≫ F.mapIso r ≪≫ (e.app (P.obj N)).symm) ≪≫ c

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

private theorem orderedFerrersOpenLargerRange : Set.range ((V).ι ≫ (g)) ⊆ Set.range j := by
  rintro _ ⟨x, rfl⟩
  rw [← Scheme.Hom.coe_opensRange]
  have hx : (s) (a ((V).ι x)) ∈ (j).opensRange := x.property
  have h := congrArg (fun f : Z ⟶ hilbertScheme K ((k + 1) + 1) ↦ f ((V).ι x))
    (orderedNestedFirstToLarge_toHilbert K k)
  change (g) ((V).ι x) = (s) (a ((V).ι x)) at h
  change (g) ((V).ι x) ∈ (j).opensRange
  exact h.symm ▸ hx

/-- The Ferrers frame trivializes the larger determinant pulled back to the
ordered preimage of the larger Ferrers open. -/
def orderedFerrersOpenLargerDeterminantTrivialization : (G).restrict (V).ι ≅
    structureModule (V).toScheme := by
  let t := IsOpenImmersion.lift j ((V).ι ≫ (g)) (orderedFerrersOpenLargerRange K E)
  have ht : t ≫ j = (V).ι ≫ (g) := IsOpenImmersion.lift_fac _ _ _
  let e : (Scheme.Modules.pullback j).obj L ≅ structureModule (Spec (CommRingCat.of A)) :=
    (Scheme.Modules.restrictFunctorIsoPullback j).symm.app L ≪≫
      largerFerrersGlobalDeterminantRestrictIso K k E ≪≫ largerFerrersDeterminantDualTrivialization K E
  exact (Scheme.Modules.restrictFunctorIsoPullback (V).ι).app G ≪≫
    (Scheme.Modules.pullbackComp (V).ι (g)).app L ≪≫
    (Scheme.Modules.pullbackCongr ht.symm).app L ≪≫ (Scheme.Modules.pullbackComp t j).symm.app L ≪≫
    (Scheme.Modules.pullback t).mapIso e ≪≫ schemeModulePullbackUnitIso t

/-- Restriction to the larger Ferrers open identifies the old determinant
direct image with the old ordered structure direct image. -/
def orderedNestedLargerDeterminantDirectImageFerrersRestrictIso :
    (orderedNestedLargerDeterminantDirectImage K k).restrict (U).ι ≅
      ((Scheme.Modules.pushforward a).obj (structureModule Z)).restrict (U).ι :=
  (pushforwardRestrictIso a U).app G ≪≫
    (Scheme.Modules.pushforward (a ∣_ (U))).mapIso
      (orderedFerrersOpenLargerDeterminantTrivialization K E ≪≫ (Scheme.Modules.restrictUnitIso (V).ι).symm) ≪≫
    (pushforwardRestrictIso a U).symm.app (structureModule Z)

variable (T : Type u) [CommRing T] [Algebra (CoordinateRing K (ferrersWords E)) T]

local notation "b" => Spec.algebraMap A T ≫ j
local notation "β" => pullback.snd (b) (s)
local notation "Y'" => haimanFerrersOrdered K E T
local notation "p'" => haimanFerrersToOrdinary K E T

omit [Algebra ℚ K] in
private theorem haimanFerrersOrdinaryRange : Set.range (β) ⊆ Set.range (U).ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  change (s) ((β) x) ∈ (j).opensRange
  let t := pullback.fst (b) (s) ≫ Spec.algebraMap A T
  have h : t ≫ j = (β) ≫ (s) := (Category.assoc _ _ _).trans pullback.condition
  have hₓ := congrArg (fun f : haimanFerrersOrdinary K E T ⟶ hilbertScheme K ((k + 1) + 1) ↦ f x) h
  exact ⟨t x, hₓ⟩

/-- The localized ordinary incidence maps to the original larger Ferrers open. -/
def haimanFerrersOrdinaryToLargerFerrersOpen : (haimanFerrersOrdinary K E T) ⟶ (U).toScheme :=
  IsOpenImmersion.lift (U).ι (β) (haimanFerrersOrdinaryRange K E T)

omit [Algebra ℚ K] in
@[reassoc]
theorem haimanFerrersOrdinaryToLargerFerrersOpen_ι :
    haimanFerrersOrdinaryToLargerFerrersOpen K E T ≫ (U).ι = (β) :=
  IsOpenImmersion.lift_fac _ _ _

/-- The ordinary inverse image factors through restriction to the larger
Ferrers open. -/
def haimanFerrersOrdinaryPullbackFerrersOpenIso :
    Scheme.Modules.pullback (β) ≅ Scheme.Modules.restrictFunctor (U).ι ⋙
      Scheme.Modules.pullback (haimanFerrersOrdinaryToLargerFerrersOpen K E T) :=
  Scheme.Modules.pullbackCongr (haimanFerrersOrdinaryToLargerFerrersOpen_ι K E T).symm ≪≫
    (Scheme.Modules.pullbackComp (haimanFerrersOrdinaryToLargerFerrersOpen K E T) (U).ι).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback (U).ι).symm
      (Scheme.Modules.pullback (haimanFerrersOrdinaryToLargerFerrersOpen K E T))

/-- The pullback of the global larger determinant direct image to the
localized ordinary nested scheme is the finite ordered structure direct image. -/
def haimanFerrersNestedDeterminantDirectImagePullbackIso :
    (Scheme.Modules.pullback (β)).obj (orderedNestedLargerDeterminantDirectImage K k) ≅
      (Scheme.Modules.pushforward (p')).obj (structureModule Y') :=
  pullbackOpenPushforwardComparisonIso a U (Scheme.Modules.pullback (β))
    (Scheme.Modules.pullback (haimanFerrersOrdinaryToLargerFerrersOpen K E T))
    (haimanFerrersOrdinaryPullbackFerrersOpenIso K E T) G (structureModule Z)
    (orderedFerrersOpenLargerDeterminantTrivialization K E ≪≫ (Scheme.Modules.restrictUnitIso (V).ι).symm)
    (haimanFerrersNestedDirectImageBaseChangeIso K E T)

end QtSelection.Geometry.Character
