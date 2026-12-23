import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedPresentations
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Separated
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# The ordered nested closed incidence

The proper ordered nested scheme is a closed incidence inside the
product of the smaller and larger ordered Hilbert schemes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (S : Type u) [CommRing S] [Algebra ℚ S] (k : ℕ)

local notation "N" => nestedHilbertScheme S (k + 1) ((k + 1) + 1)
local notation "Y" => orderedNestedFirstScheme S k
local notation "p₁" => nestedHilbertFirstProjection S (k + 1) ((k + 1) + 1)
local notation "p₂" => nestedHilbertSecondProjection S (k + 1) ((k + 1) + 1)
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "X₁" => isospectralHilbertScheme S hn
local notation "sm" => orderedNestedFirstToSmall S k
local notation "g" => orderedNestedFirstToLarge S k
local notation "a" => orderedNestedFirstToNested S k

@[reassoc]
theorem orderedNestedFirstToSmall_comp_toBase :
    sm ≫ isospectralToBase S hn = g ≫ isospectralToBase S hm := by
  change sm ≫ isospectralToHilbert S hn ≫ hilbertToBase S (k + 1) =
    g ≫ isospectralToHilbert S hm ≫ hilbertToBase S ((k + 1) + 1)
  calc
    sm ≫ isospectralToHilbert S hn ≫ hilbertToBase S (k + 1) =
        a ≫ p₁ ≫ hilbertToBase S (k + 1) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ hilbertToBase S (k + 1)) (orderedNestedFirst_toHilbert S k).symm).trans
          (Category.assoc _ _ _))
    _ = a ≫ p₂ ≫ hilbertToBase S ((k + 1) + 1) :=
      congrArg (a ≫ ·) (nestedHilbertFirstProjection_comp_base S (k + 1) ((k + 1) + 1))
    _ = g ≫ isospectralToHilbert S hm ≫ hilbertToBase S ((k + 1) + 1) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ hilbertToBase S ((k + 1) + 1)) (orderedNestedFirstToLarge_toHilbert S k).symm).trans
          (Category.assoc _ _ _))

/-- The two ordered members of a nested flag. -/
def orderedNestedIncidenceMap : Y ⟶ isospectralPair S hn hm :=
  pullback.lift sm g (orderedNestedFirstToSmall_comp_toBase S k)

@[reassoc (attr := simp)]
theorem orderedNestedIncidenceMap_fst :
    orderedNestedIncidenceMap S k ≫ pullback.fst _ _ = sm :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem orderedNestedIncidenceMap_snd :
    orderedNestedIncidenceMap S k ≫ pullback.snd _ _ = g :=
  pullback.lift_snd _ _ _

omit [Algebra ℚ S] in
private theorem nestedHilbertProjections_hom_ext {T : Scheme.{u}} {f f' : T ⟶ N}
    (h₁ : f ≫ p₁ = f' ≫ p₁) (h₂ : f ≫ p₂ = f' ≫ p₂) : f = f' := by
  apply (cancel_mono (nestedHilbertInclusion S (k + 1) ((k + 1) + 1))).mp
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)

theorem orderedNestedFirst_hom_ext_of_small_large {T : Scheme.{u}} {f f' : T ⟶ Y}
    (h₁ : f ≫ sm = f' ≫ sm) (h₂ : f ≫ g = f' ≫ g) : f = f' := by
  have h₀ : f ≫ a = f' ≫ a := by
    apply nestedHilbertProjections_hom_ext S k
    · calc
        (f ≫ a) ≫ p₁ = (f ≫ sm) ≫ isospectralToHilbert S hn :=
          (Category.assoc _ _ _).trans
            ((congrArg (f ≫ ·) (orderedNestedFirst_toHilbert S k)).trans (Category.assoc _ _ _).symm)
        _ = (f' ≫ sm) ≫ isospectralToHilbert S hn := congrArg (· ≫ isospectralToHilbert S hn) h₁
        _ = (f' ≫ a) ≫ p₁ := (Category.assoc _ _ _).trans
          ((congrArg (f' ≫ ·) (orderedNestedFirst_toHilbert S k).symm).trans (Category.assoc _ _ _).symm)
    · calc
        (f ≫ a) ≫ p₂ = (f ≫ g) ≫ isospectralToHilbert S hm :=
          (Category.assoc _ _ _).trans
            ((congrArg (f ≫ ·) (orderedNestedFirstToLarge_toHilbert S k).symm).trans (Category.assoc _ _ _).symm)
        _ = (f' ≫ g) ≫ isospectralToHilbert S hm := congrArg (· ≫ isospectralToHilbert S hm) h₂
        _ = (f' ≫ a) ≫ p₂ := (Category.assoc _ _ _).trans
          ((congrArg (f' ≫ ·) (orderedNestedFirstToLarge_toHilbert S k)).trans (Category.assoc _ _ _).symm)
  apply (cancel_mono (schemeReductionι (pullback (p₁) (isospectralToHilbert S hn)))).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc] using h₀
  · simpa only [Category.assoc] using h₁

instance : Mono (orderedNestedIncidenceMap S k) := by
  constructor
  intro T f f' h
  apply orderedNestedFirst_hom_ext_of_small_large S k
  · have h' (v : T ⟶ Y) : (v ≫ orderedNestedIncidenceMap S k) ≫ pullback.fst _ _ =
        v ≫ sm :=
      (Category.assoc v _ _).trans (congrArg (v ≫ ·) (orderedNestedIncidenceMap_fst S k))
    exact (h' f).symm.trans ((congrArg (· ≫ pullback.fst _ _) h).trans (h' f'))
  · have h' (v : T ⟶ Y) : (v ≫ orderedNestedIncidenceMap S k) ≫ pullback.snd _ _ =
        v ≫ g :=
      (Category.assoc v _ _).trans (congrArg (v ≫ ·) (orderedNestedIncidenceMap_snd S k))
    exact (h' f).symm.trans ((congrArg (· ≫ pullback.snd _ _) h).trans (h' f'))

instance : IsClosedImmersion (orderedNestedIncidenceMap S k) := by
  apply (IsClosedImmersion.iff_isProper_and_mono (f := orderedNestedIncidenceMap S k)).mpr
  refine ⟨?_, inferInstance⟩
  let π := pullback.snd (isospectralToBase S hn) (isospectralToBase S hm)
  let : IsProper (orderedNestedIncidenceMap S k ≫ π) :=
    (orderedNestedIncidenceMap_snd S k).symm ▸ inferInstanceAs (IsProper g)
  exact IsProper.of_comp _ π

/-- A nested flag with its actual smaller ordering gives a point of the
ordered nested scheme over every reduced test scheme. -/
def orderedNestedFirstLift {T : Scheme.{u}} [IsReduced T]
    (f : T ⟶ N) (b : T ⟶ X₁) (h : f ≫ p₁ = b ≫ isospectralToHilbert S hn) : T ⟶ Y :=
  liftToSchemeReduction (pullback.lift f b h)

@[reassoc (attr := simp)]
theorem orderedNestedFirstLift_comp_toNested {T : Scheme.{u}} [IsReduced T]
    (f : T ⟶ N) (b : T ⟶ X₁) (h : f ≫ p₁ = b ≫ isospectralToHilbert S hn) :
    orderedNestedFirstLift S k f b h ≫ a = f := by
  simp only [orderedNestedFirstLift, liftToSchemeReduction_comp_assoc, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem orderedNestedFirstLift_comp_toSmall {T : Scheme.{u}} [IsReduced T]
    (f : T ⟶ N) (b : T ⟶ X₁) (h : f ≫ p₁ = b ≫ isospectralToHilbert S hn) :
    orderedNestedFirstLift S k f b h ≫ sm = b := by
  simp only [orderedNestedFirstLift, liftToSchemeReduction_comp_assoc, pullback.lift_snd]

end QtSelection.Geometry.MonomialChart.Atlas
