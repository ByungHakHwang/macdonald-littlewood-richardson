import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Base change of relative products

The product over a base of two base-changed objects is itself the
base change of their product over the original base.
-/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.IsPullback

variable {C : Type u} [Category.{v} C]

/-- The relative product of two Cartesian squares over the same base map is Cartesian. -/
theorem relativeProduct {X' Y' S' X Y S : C}
    {π' : X' ⟶ S'} {ρ' : Y' ⟶ S'} {π : X ⟶ S} {ρ : Y ⟶ S}
    {a : X' ⟶ X} {b : Y' ⟶ Y} {q : S' ⟶ S}
    [HasPullback π' ρ'] [HasPullback π ρ]
    (hX : IsPullback a π' π q) (hY : IsPullback b ρ' ρ q) :
    IsPullback (pullback.map π' ρ' π ρ a b q hX.w.symm hY.w.symm)
      (pullback.fst π' ρ' ≫ π') (pullback.fst π ρ ≫ π) q := by
  let f := pullback.map π' ρ' π ρ a b q hX.w.symm hY.w.symm
  change IsPullback f (pullback.fst π' ρ' ≫ π') (pullback.fst π ρ ≫ π) q
  have hf : f ≫ (pullback.fst π ρ ≫ π) = (pullback.fst π' ρ' ≫ π') ≫ q := by
    simp only [f, pullback.lift_fst_assoc, Category.assoc, hX.w]
  let l (s : PullbackCone (pullback.fst π ρ ≫ π) q) :=
    hX.lift (s.fst ≫ pullback.fst π ρ) s.snd (by
      simpa only [Category.assoc] using s.condition)
  let r (s : PullbackCone (pullback.fst π ρ ≫ π) q) :=
    hY.lift (s.fst ≫ pullback.snd π ρ) s.snd (by
      rw [Category.assoc, ← pullback.condition]
      exact s.condition)
  let lift (s : PullbackCone (pullback.fst π ρ ≫ π) q) : s.pt ⟶ pullback π' ρ' :=
    pullback.lift (l s) (r s) (by simp only [l, r, IsPullback.lift_snd])
  refine ⟨⟨hf⟩, ⟨PullbackCone.IsLimit.mk hf lift ?_ ?_ ?_⟩⟩
  · intro s
    apply pullback.hom_ext
    · simp only [lift, f, l, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        IsPullback.lift_fst]
    · simp only [lift, f, r, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        IsPullback.lift_fst]
  · intro s
    simp only [lift, l, pullback.lift_fst_assoc, IsPullback.lift_snd]
  · intro s g hgBase hg
    apply pullback.hom_ext
    · apply hX.hom_ext
      · have h := congrArg (fun k ↦ k ≫ pullback.fst π ρ) hgBase
        simpa only [f, lift, l, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          IsPullback.lift_fst] using h
      · simpa only [lift, l, Category.assoc, pullback.lift_fst, IsPullback.lift_snd] using hg
    · apply hY.hom_ext
      · have h := congrArg (fun k ↦ k ≫ pullback.snd π ρ) hgBase
        simpa only [f, lift, r, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          IsPullback.lift_fst] using h
      · rw [Category.assoc, ← pullback.condition]
        simpa only [lift, r, Category.assoc, pullback.lift_snd, IsPullback.lift_snd] using hg

end CategoryTheory.IsPullback
