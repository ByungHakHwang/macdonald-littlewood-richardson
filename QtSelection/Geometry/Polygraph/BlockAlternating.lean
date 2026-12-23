module

public import QtSelection.Geometry.Polygraph.AddedLabelRelabel
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Alternation on consecutive groups of added labels

The restriction to the assignment using the identity in every group is
faithful on functions alternating in each group.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] [CharZero K] (ι β : Type*) [Fintype ι] [Fintype β] [DecidableEq ι]

local notation "A" => CoordinateRing K ι (β × ι)

/-- The added-label map acting independently within each group. -/
def blockLabelMap (w : β → Equiv.Perm ι) : β × ι → β × ι :=
  fun p ↦ (p.1, w p.1 p.2)

/-- The product of the sign characters in the added groups. -/
def blockLabelSign (w : β → Equiv.Perm ι) : ℤ :=
  ∏ b, ((Equiv.Perm.sign (w b) : ℤˣ) : ℤ)

/-- A polygraph function transforming by the sign in every group. -/
def IsBlockAlternating (a : A) : Prop :=
  ∀ w : β → Equiv.Perm ι, relabelAdded K ι (β × ι) (blockLabelMap ι β w) a =
    blockLabelSign ι β w • a

/-- Restriction to the assignment listing each original label once per group. -/
abbrev identityBlockRestriction : A →ₐ[K] OrderedRing K ι :=
  restrict K ι (β × ι) Prod.snd

private theorem blockLabelSign_swap {b : β} [DecidableEq β] {i j : ι} (hij : i ≠ j) :
    blockLabelSign ι β (Function.update (fun _ ↦ 1) b (Equiv.swap i j)) = -1 := by
  unfold blockLabelSign
  rw [Finset.prod_eq_single b]
  · simp [hij]
  · intro a _ hab
    simp [Function.update_of_ne hab]
  · exact fun h ↦ (h (Finset.mem_univ b)).elim

private theorem restrict_eq_zero_of_fiberCollision {a : A} (ha : IsBlockAlternating K ι β a)
    (f : β × ι → ι) (b : β) (i j : ι) (hij : i ≠ j) (h : f (b, i) = f (b, j)) :
    restrict K ι (β × ι) f a = 0 := by
  classical
  let w : β → Equiv.Perm ι := Function.update (fun _ ↦ 1) b (Equiv.swap i j)
  have hfixed : f ∘ blockLabelMap ι β w = f := by
    funext ⟨c, k⟩
    by_cases hc : c = b
    · subst c
      change f (b, w b k) = f (b, k)
      by_cases hk : k = i
      · subst k
        simpa [w, Equiv.swap_apply_left] using h.symm
      · by_cases hl : k = j
        · subst k
          simpa [w, Equiv.swap_apply_right] using h
        · simp [w, Equiv.swap_apply_of_ne_of_ne hk hl]
    · change f (c, w c k) = f (c, k)
      simp [w, Function.update_of_ne hc]
  have he : restrict K ι (β × ι) f a = -restrict K ι (β × ι) f a := by
    have he' := congrArg (restrict K ι (β × ι) f) (ha w)
    rw [restrict_relabelAdded, hfixed, map_zsmul, blockLabelSign_swap ι β hij, neg_one_zsmul] at he'
    exact he'
  have htwo : (2 : K) • restrict K ι (β × ι) f a = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr he
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Evaluation on the identity assignment detects every block-alternating function. -/
theorem eq_zero_of_identityBlockRestriction_of_blockAlternating {a : A}
    (ha : IsBlockAlternating K ι β a) (h : identityBlockRestriction K ι β a = 0) : a = 0 := by
  classical
  apply toSections_injective K ι (β × ι)
  funext f
  change restrict K ι (β × ι) f a = 0
  by_cases hf : ∀ b : β, Function.Injective (fun i : ι ↦ f (b, i))
  · let w (b : β) := Equiv.ofBijective (fun i : ι ↦ f (b, i))
      ⟨hf b, Finite.surjective_of_injective (hf b)⟩
    have he : Prod.snd ∘ blockLabelMap ι β w = f := by
      funext ⟨b, i⟩
      rfl
    rw [← he, ← restrict_relabelAdded, ha w, map_zsmul]
    change blockLabelSign ι β w • identityBlockRestriction K ι β a = 0
    rw [h, smul_zero]
  · obtain ⟨b, hb⟩ := not_forall.mp hf
    have hc : ∃ i j, f (b, i) = f (b, j) ∧ i ≠ j := by
      by_contra hn
      apply hb
      intro i j he
      by_contra hne
      exact hn ⟨i, j, he, hne⟩
    obtain ⟨i, j, hij, hne⟩ := hc
    exact restrict_eq_zero_of_fiberCollision K ι β ha f b i j hne hij

/-- Two block-alternating polygraph functions agreeing on the identity
assignment agree everywhere. -/
theorem identityBlockRestriction_injOn_blockAlternating :
    Set.InjOn (identityBlockRestriction K ι β) {a : A | IsBlockAlternating K ι β a} := by
  intro a ha b hb hab
  apply sub_eq_zero.mp
  apply eq_zero_of_identityBlockRestriction_of_blockAlternating K ι β
  · intro w
    rw [map_sub, ha w, hb w, zsmul_sub]
  · simp only [map_sub, hab, sub_self]

end QtSelection.Geometry.Polygraph
