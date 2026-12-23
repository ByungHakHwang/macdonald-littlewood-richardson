import QtSelection.Geometry.MonomialChart.Atlas.BaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualLinear

/-!
# Base change of the fixed residual ambient
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] (n : ℕ)

/-- The common coefficient map of the containing family and the residual point. -/
abbrev nestedResidualAmbientToBase (R : Type u) [CommRing R] :
    nestedHilbertResidualAmbient R n ⟶ Spec (CommRingCat.of R) :=
  pullback.fst (hilbertToBase R (n + 1)) (hilbertToBase R 1) ≫ hilbertToBase R (n + 1)

local notation "fstR(" R ")" => pullback.fst (hilbertToBase R (n + 1)) (hilbertToBase R 1)
local notation "sndR(" R ")" => pullback.snd (hilbertToBase R (n + 1)) (hilbertToBase R 1)
local notation "bR(" R ")" => nestedResidualAmbientToBase n R
local notation "c" => Spec.algebraMap S T
local notation "p" => ferrersCoefficientMap S T (Nat.succ_pos n)
local notation "q" => ferrersCoefficientMap S T Nat.one_pos

/-- The ambient product map induced by a change of coefficient ring. -/
def nestedResidualAmbientCoefficientMap :
    nestedHilbertResidualAmbient T n ⟶ nestedHilbertResidualAmbient S n :=
  pullback.lift (fstR(T) ≫ p) (sndR(T) ≫ q) (by
    simp only [Category.assoc]
    rw [show p ≫ hilbertToBase S (n + 1) = hilbertToBase T (n + 1) ≫ c from
        ferrersCoefficientMap_over_base S T (Nat.succ_pos n),
      show q ≫ hilbertToBase S 1 = hilbertToBase T 1 ≫ c from
        ferrersCoefficientMap_over_base S T Nat.one_pos,
      pullback.condition_assoc])

local notation "f" => nestedResidualAmbientCoefficientMap S T n

@[reassoc (attr := simp)]
theorem nestedResidualAmbientCoefficientMap_fst : f ≫ (fstR(S)) = (fstR(T)) ≫ p :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem nestedResidualAmbientCoefficientMap_snd : f ≫ (sndR(S)) = (sndR(T)) ≫ q :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem nestedResidualAmbientCoefficientMap_overBase : f ≫ (bR(S)) = (bR(T)) ≫ c := by
  rw [← Category.assoc, nestedResidualAmbientCoefficientMap_fst, Category.assoc,
    show p ≫ hilbertToBase S (n + 1) = hilbertToBase T (n + 1) ≫ c from
      ferrersCoefficientMap_over_base S T (Nat.succ_pos n)]
  exact (Category.assoc _ _ _).symm

/-- The product ambient over the new coefficient ring is its base change. -/
theorem isPullback_nestedResidualAmbientCoefficientMap : IsPullback f (bR(T)) (bR(S)) c := by
  let h₁ : IsPullback p (hilbertToBase T (n + 1)) (hilbertToBase S (n + 1)) c :=
    isPullback_ferrersCoefficientMap S T (Nat.succ_pos n)
  let h₂ : IsPullback q (hilbertToBase T 1) (hilbertToBase S 1) c :=
    isPullback_ferrersCoefficientMap S T Nat.one_pos
  let l₁ (d : PullbackCone (bR(S)) c) := h₁.lift (d.fst ≫ fstR(S)) d.snd
    ((Category.assoc _ _ _).trans d.condition)
  let l₂ (d : PullbackCone (bR(S)) c) := h₂.lift (d.fst ≫ sndR(S)) d.snd (by
    rw [Category.assoc, ← pullback.condition]
    exact d.condition)
  let l (d : PullbackCone (bR(S)) c) : d.pt ⟶ nestedHilbertResidualAmbient T n :=
    pullback.lift (l₁ d) (l₂ d) (by simp [l₁, l₂])
  have hl₁ (d : PullbackCone bR(S) c) : l d ≫ fstR(T) = l₁ d := pullback.lift_fst _ _ _
  have hl₂ (d : PullbackCone bR(S) c) : l d ≫ sndR(T) = l₂ d := pullback.lift_snd _ _ _
  have proj₁ {W : Scheme.{u}} (a : W ⟶ nestedHilbertResidualAmbient T n) :
      (a ≫ f) ≫ fstR(S) = (a ≫ fstR(T)) ≫ p :=
    (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) (nestedResidualAmbientCoefficientMap_fst S T n)).trans
        (Category.assoc _ _ _).symm)
  have proj₂ {W : Scheme.{u}} (a : W ⟶ nestedHilbertResidualAmbient T n) :
      (a ≫ f) ≫ sndR(S) = (a ≫ sndR(T)) ≫ q :=
    (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) (nestedResidualAmbientCoefficientMap_snd S T n)).trans
        (Category.assoc _ _ _).symm)
  have hf₁ (d : PullbackCone bR(S) c) : (l d ≫ f) ≫ fstR(S) = d.fst ≫ fstR(S) :=
    (proj₁ (l d)).trans
      ((congrArg (· ≫ p) (hl₁ d)).trans (h₁.lift_fst _ _ _))
  have hf₂ (d : PullbackCone bR(S) c) : (l d ≫ f) ≫ sndR(S) = d.fst ≫ sndR(S) :=
    (proj₂ (l d)).trans
      ((congrArg (· ≫ q) (hl₂ d)).trans (h₂.lift_fst _ _ _))
  have hb (d : PullbackCone bR(S) c) : l d ≫ bR(T) = d.snd :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ hilbertToBase T (n + 1)) (hl₁ d)).trans (h₁.lift_snd _ _ _))
  let w := nestedResidualAmbientCoefficientMap_overBase S T n
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w l ?_ hb ?_)
  · intro d
    exact pullback.hom_ext (hf₁ d) (hf₂ d)
  · intro d a ha hb'
    apply pullback.hom_ext
    · apply h₁.hom_ext
      · exact (proj₁ a).symm.trans
          ((congrArg (· ≫ fstR(S)) ha).trans ((hf₁ d).symm.trans (proj₁ (l d))))
      · exact (Category.assoc _ _ _).trans (hb'.trans ((hb d).symm.trans (Category.assoc _ _ _).symm))
    · apply h₂.hom_ext
      · exact (proj₂ a).symm.trans
          ((congrArg (· ≫ sndR(S)) ha).trans ((hf₂ d).symm.trans (proj₂ (l d))))
      · have h {W : Scheme.{u}} (a : W ⟶ nestedHilbertResidualAmbient T n) :
            (a ≫ sndR(T)) ≫ hilbertToBase T 1 = a ≫ bR(T) :=
          (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (pullback.condition).symm)
        exact (h a).trans (hb'.trans ((hb d).symm.trans (h (l d)).symm))

end QtSelection.Geometry.MonomialChart.Atlas
