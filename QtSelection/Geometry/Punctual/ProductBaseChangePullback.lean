import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Base change of a product along two compatible maps
-/

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Punctual

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {T S H₁ H₂ X₁ X₂ P₁ P₂ : C}

/-- The product of two maps of objects over the same base. -/
def relativeProductMap (f₁ : H₁ ⟶ T) (f₂ : H₂ ⟶ T)
    (p₁ : X₁ ⟶ H₁) (p₂ : X₂ ⟶ H₂) :
    pullback (p₁ ≫ f₁) (p₂ ≫ f₂) ⟶ pullback f₁ f₂ :=
  pullback.lift (pullback.fst _ _ ≫ p₁) (pullback.snd _ _ ≫ p₂) (by
    simp only [Category.assoc]
    exact pullback.condition)

variable (f₁ : H₁ ⟶ T) (f₂ : H₂ ⟶ T)
variable {p₁ : X₁ ⟶ H₁} {p₂ : X₂ ⟶ H₂} {g₁ : S ⟶ H₁} {g₂ : S ⟶ H₂}
variable {s₁ : P₁ ⟶ S} {s₂ : P₂ ⟶ S} {x₁ : P₁ ⟶ X₁} {x₂ : P₂ ⟶ X₂}

/-- The map to the original product from the product of the two pullbacks. -/
def productOfPullbacksMap (h₁ : IsPullback s₁ x₁ g₁ p₁) (h₂ : IsPullback s₂ x₂ g₂ p₂)
    (hg : g₁ ≫ f₁ = g₂ ≫ f₂) :
    pullback s₁ s₂ ⟶ pullback (p₁ ≫ f₁) (p₂ ≫ f₂) :=
  pullback.lift (pullback.fst s₁ s₂ ≫ x₁) (pullback.snd s₁ s₂ ≫ x₂) (by
    simp only [Category.assoc, ← h₁.w_assoc, ← h₂.w_assoc, ← hg, pullback.condition_assoc])

/-- The product of the two individual pullbacks is the simultaneous base
change of the original product. -/
theorem isPullback_productOfPullbacks
    (h₁ : IsPullback s₁ x₁ g₁ p₁) (h₂ : IsPullback s₂ x₂ g₂ p₂)
    (hg : g₁ ≫ f₁ = g₂ ≫ f₂) :
    IsPullback (pullback.fst s₁ s₂ ≫ s₁) (productOfPullbacksMap f₁ f₂ h₁ h₂ hg)
      (pullback.lift g₁ g₂ hg) (relativeProductMap f₁ f₂ p₁ p₂) := by
  let a := pullback.lift g₁ g₂ hg
  let b := relativeProductMap f₁ f₂ p₁ p₂
  let r := productOfPullbacksMap f₁ f₂ h₁ h₂ hg
  have hComm : (pullback.fst s₁ s₂ ≫ s₁) ≫ a = r ≫ b := by
    apply pullback.hom_ext
    · simp [a, b, r, relativeProductMap, productOfPullbacksMap, ← h₁.w]
    · simp [a, b, r, relativeProductMap, productOfPullbacksMap, ← h₂.w, pullback.condition_assoc]
  have hLeft (c : PullbackCone a b) : c.fst ≫ g₁ = (c.snd ≫ pullback.fst _ _) ≫ p₁ := by
    simpa only [a, b, Category.assoc, pullback.lift_fst, relativeProductMap] using
      congrArg (fun k ↦ k ≫ pullback.fst f₁ f₂) c.condition
  have hRight (c : PullbackCone a b) : c.fst ≫ g₂ = (c.snd ≫ pullback.snd _ _) ≫ p₂ := by
    simpa only [a, b, Category.assoc, pullback.lift_snd, relativeProductMap] using
      congrArg (fun k ↦ k ≫ pullback.snd f₁ f₂) c.condition
  let l₁ (c : PullbackCone a b) := h₁.lift c.fst (c.snd ≫ pullback.fst _ _) (hLeft c)
  let l₂ (c : PullbackCone a b) := h₂.lift c.fst (c.snd ≫ pullback.snd _ _) (hRight c)
  let l (c : PullbackCone a b) : c.pt ⟶ pullback s₁ s₂ :=
    pullback.lift (l₁ c) (l₂ c) (by simp [l₁, l₂])
  refine IsPullback.of_isLimit' ⟨hComm⟩ (PullbackCone.IsLimit.mk hComm l ?_ ?_ ?_)
  · intro c
    simp [l, l₁]
  · intro c
    apply pullback.hom_ext
    · simp [r, l, l₁, productOfPullbacksMap]
    · simp [r, l, l₂, productOfPullbacksMap]
  · intro c k hk₁ hk₂
    apply pullback.hom_ext
    · apply h₁.hom_ext
      · simpa [l, l₁, Category.assoc] using hk₁
      · have h := congrArg (fun w ↦ w ≫ pullback.fst (p₁ ≫ f₁) (p₂ ≫ f₂)) hk₂
        simpa [r, l, l₁, productOfPullbacksMap, Category.assoc] using h
    · apply h₂.hom_ext
      · rw [Category.assoc, ← pullback.condition]
        simpa [l, l₂, Category.assoc] using hk₁
      · have h := congrArg (fun w ↦ w ≫ pullback.snd (p₁ ≫ f₁) (p₂ ≫ f₂)) hk₂
        simpa [r, l, l₂, productOfPullbacksMap, Category.assoc] using h

end

end QtSelection.Geometry.Punctual
