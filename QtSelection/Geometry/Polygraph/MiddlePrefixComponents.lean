import QtSelection.Geometry.Polygraph.RotatedSpecialRankTwo

/-!
# The two component decompositions in the middle prefix step
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι] [DecidableEq κ]
variable (i : ι) (earlier : Finset κ) (t : κ)

local notation "A" => CoordinateRing K ι κ
local notation "I₀" => arrangementIdeal K ι κ 1 (Singleton.singleton i : Finset ι) earlier
local notation "I₁" => arrangementIdeal K ι κ 1 (Singleton.singleton i : Finset ι) (insert t earlier)

/-- The additional components in the earlier arrangement, Haiman's equation (139). -/
def middlePrefixNewComponentIdeal : Ideal A :=
  assignmentFamilyCutIdeal K ι κ (freshAssignmentFamily ι κ (fun u ↦ u = i) earlier t) (.inr t)

/-- The rotated smaller special arrangement, complementary to the new components. -/
def middlePrefixSmallerSpecialIdeal : Ideal A :=
  assignmentFamilyCutIdeal K ι κ (freshAssignmentFamily ι κ (fun u ↦ u ≠ i) earlier t) (.inr t)

/-- The rotated larger special arrangement of the same fresh-label condition. -/
def middlePrefixLargerSpecialIdeal : Ideal A :=
  assignmentFamilyCutIdeal K ι κ (freshAssignmentFamily ι κ (fun _ ↦ True) earlier t) (.inr t)

local notation "Z₀" => middlePrefixNewComponentIdeal K ι κ i earlier t
local notation "Zsmall" => middlePrefixSmallerSpecialIdeal K ι κ i earlier t
local notation "Zlarge" => middlePrefixLargerSpecialIdeal K ι κ earlier t

private theorem earlier_image_subset_after_insert (f : κ → ι) :
    earlier.image f ⊆ (insert t earlier).image f :=
  Finset.image_subset_image (Finset.subset_insert _ _)

/-- Haiman's equation (140) on the actual polygraph coordinate ring. -/
theorem earlierPrefix_arrangementIdeal_eq_inf :
    I₀ = I₁ ⊓ Z₀ := by
  ext a
  rw [Ideal.mem_inf, mem_singleOriginal_arrangement_iff K ι κ i earlier,
    mem_singleOriginal_arrangement_iff K ι κ i (insert t earlier),
    middlePrefixNewComponentIdeal, mem_assignmentFamilyCutIdeal_iff]
  simp only [← ker_eraseHorizontal]
  constructor
  · intro ha
    constructor
    · exact fun f hf ↦ ha f (fun h ↦ hf (earlier_image_subset_after_insert ι κ earlier t f h))
    · intro f
      have hft : f.val t = i := f.property.1
      have havoid : i ∉ earlier.image f.val := by
        have h := f.property.2
        change f.val t ∉ earlier.image f.val at h
        rwa [hft] at h
      change eraseHorizontal K ι {f.val t} (restrict K ι κ f.val a) = 0
      rw [hft]
      exact ha f.val havoid
  · rintro ⟨hNew, hSpecial⟩ f hf
    by_cases ht : f t = i
    · have hFresh : f ∈ freshAssignmentFamily ι κ (fun u ↦ u = i) earlier t := ⟨ht, ht.symm ▸ hf⟩
      have hs := hSpecial ⟨f, hFresh⟩
      change eraseHorizontal K ι {f t} (restrict K ι κ f a) = 0 at hs
      rwa [ht] at hs
    · apply hNew f
      intro hmem
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hmem
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ht he
      · exact hf (Finset.mem_image.mpr ⟨j, hj, he⟩)

omit [DecidableEq κ] in
/-- Haiman's equation (138) after the original-label cyclic shift, as an exact ideal equality. -/
theorem largerSpecialIdeal_eq_inf :
    Zlarge = Zsmall ⊓ Z₀ := by
  ext a
  rw [Ideal.mem_inf, middlePrefixLargerSpecialIdeal, middlePrefixSmallerSpecialIdeal,
    middlePrefixNewComponentIdeal, mem_assignmentFamilyCutIdeal_iff,
    mem_assignmentFamilyCutIdeal_iff, mem_assignmentFamilyCutIdeal_iff]
  constructor
  · intro h
    exact ⟨fun f ↦ h ⟨f.val, trivial, f.property.2⟩, fun f ↦ h ⟨f.val, trivial, f.property.2⟩⟩
  · rintro ⟨hSmall, hNew⟩ f
    by_cases he : f.val t = i
    · exact hNew ⟨f.val, he, f.property.2⟩
    · exact hSmall ⟨f.val, he, f.property.2⟩

section LabelPrefix

open RankTwo (labelPrefix mem_labelPrefix)

theorem labelPrefix_one_eq_zero (n : ℕ) : labelPrefix (n + 1) 1 = ({0} : Finset (Fin (n + 1))) := by
  ext i
  rw [mem_labelPrefix, Finset.mem_singleton]
  exact ⟨fun hi ↦ Fin.ext (Nat.lt_one_iff.mp hi), by rintro rfl; exact Nat.zero_lt_one⟩

/-- The distinguished label is excluded from the earlier prefix. -/
theorem middlePrefix_not_mem_earlier {l : ℕ} (t : Fin (l + 1)) : t ∉ labelPrefix (l + 1) t.val := by
  rw [mem_labelPrefix]
  exact lt_irrefl _

/-- Appending the distinguished label gives the next prefix. -/
theorem middlePrefix_insert_earlier_eq {l : ℕ} (t : Fin (l + 1)) :
    insert t (labelPrefix (l + 1) t.val) = labelPrefix (l + 1) (t.val + 1) := by
  ext i
  rw [Finset.mem_insert, mem_labelPrefix, mem_labelPrefix]
  constructor
  · rintro (rfl | h)
    · exact Nat.lt_succ_self _
    · exact h.trans (Nat.lt_succ_self _)
  · intro h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h)

end LabelPrefix

end QtSelection.Geometry.Polygraph
