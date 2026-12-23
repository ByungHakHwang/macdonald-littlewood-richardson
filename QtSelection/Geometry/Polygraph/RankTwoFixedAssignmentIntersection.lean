import QtSelection.Geometry.Polygraph.RankTwoSplitPrefixCuts

/-!
# The rank-two scheme intersection in Haiman's Lemma 4.10.6
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

section FixedCuts

variable (R : Type*) [CommRing R] (ι κ₀ κ₁ : Type*)

local notation "A" => CoordinateRing R ι (κ₀ ⊕ κ₁)
local notation "B" => CoordinateRing R ι κ₁
local notation "q" => Ideal.Quotient.mk (relations R ι (κ₀ ⊕ κ₁))
local notation "qB" => Ideal.Quotient.mk (relations R ι κ₁)

/-- Fix some added assignments and set one original horizontal coordinate to zero. -/
def fixedAssignmentOriginalCut (h : κ₀ → ι) (i : ι) : Ideal A :=
  Ideal.span ({q (X (.inl (i, false)))} : Set A) ⊔ fixedAddedLabelIdeal R ι κ₀ κ₁ h

theorem fixedAssignmentOriginalCut_eq_comap (h : κ₀ → ι) (i : ι) :
    fixedAssignmentOriginalCut R ι κ₀ κ₁ h i =
      (Ideal.span ({qB (X (.inl (i, false)))} : Set B)).comap (fixAddedLabels R ι κ₀ κ₁ h).toRingHom := by
  let f := fixAddedLabels R ι κ₀ κ₁ h
  have hf : Function.Surjective f.toRingHom :=
    (fixAddedLabels_leftInverse R ι κ₀ κ₁ h).surjective
  have hGen : (Ideal.span ({q (X (.inl (i, false)))} : Set A)).map f.toRingHom =
      Ideal.span ({qB (X (.inl (i, false)))} : Set B) := by
    rw [Ideal.map_span, Set.image_singleton]
    simp [f, fixAddedLabels_mk, fixedAddedSubstitution]
  rw [← hGen, Ideal.comap_map_of_surjective _ hf, ← RingHom.ker_eq_comap_bot]
  exact congrArg (fun I ↦ Ideal.span ({q (X (.inl (i, false)))} : Set A) ⊔ I)
    (fixAddedLabels_ker R ι κ₀ κ₁ h).symm

variable [DecidableEq ι]

/-- The displayed generators impose precisely the assignment sections with
the fixed labels and the chosen horizontal cut. -/
theorem fixedAssignmentOriginalCut_eq_sectionIntersection (h : κ₀ → ι) (i : ι) :
    fixedAssignmentOriginalCut R ι κ₀ κ₁ h i =
      ⨅ f : κ₁ → ι, RingHom.ker
        ((eraseHorizontal R ι {i}).comp (restrict R ι (κ₀ ⊕ κ₁) (Sum.elim h f))).toRingHom := by
  ext a
  rw [fixedAssignmentOriginalCut_eq_comap, Ideal.mem_comap, mem_originalHorizontalPrincipal_iff,
    Ideal.mem_iInf]
  constructor
  · intro hCut f
    have he := hCut f
    change eraseHorizontal R ι {i} (restrict R ι κ₁ f (fixAddedLabels R ι κ₀ κ₁ h a)) = 0 at he
    rwa [restrict_fixAddedLabels] at he
  · intro hCut f
    change eraseHorizontal R ι {i} (restrict R ι κ₁ f (fixAddedLabels R ι κ₀ κ₁ h a)) = 0
    rw [restrict_fixAddedLabels]
    exact hCut f

end FixedCuts

namespace RankTwo

variable (R : Type*) [CommRing R] (κ₀ κ₁ : Type*)

local notation "ι" => Fin 2
local notation "A" => CoordinateRing R ι (κ₀ ⊕ κ₁)
local notation "q" => Ideal.Quotient.mk (relations R ι (κ₀ ⊕ κ₁))
local notation "H" h:max i:max => fixedAssignmentOriginalCut R ι κ₀ κ₁ h i
local notation "G" h:max => fixedAddedLabelIdeal R ι κ₀ κ₁ h
local notation "diff" h:max j:max => fixedAddedLabelDifference R ι κ₀ κ₁ h j

private abbrev xFixed (i : Fin 2) : A := q (x R (κ₀ ⊕ κ₁) i)
private abbrev yFixed (i : Fin 2) : A := q (y R (κ₀ ⊕ κ₁) i)

local notation "x₀" => xFixed R κ₀ κ₁ 0
local notation "x₁" => xFixed R κ₀ κ₁ 1
local notation "y₀" => yFixed R κ₀ κ₁ 0
local notation "y₁" => yFixed R κ₀ κ₁ 1

/-- The common scheme intersection when two fixed assignments disagree at a distinguished label. -/
def commonFixedAssignmentCut : Ideal A :=
  Ideal.span ({x₀, x₁, y₀ - y₁} : Set A) ⊔ fixedAddedLabelIdeal R ι κ₀ κ₁ (fun _ ↦ 0)

local notation "J" => commonFixedAssignmentCut R κ₀ κ₁

private theorem fixedAssignmentOriginalCut_le_common (h : κ₀ → ι) (i : ι) : H h i ≤ J := by
  apply sup_le
  · rw [Ideal.span_singleton_le_iff_mem]
    apply (le_sup_left : Ideal.span {x₀, x₁, y₀ - y₁} ≤ J)
    fin_cases i <;> exact Ideal.subset_span (by simp)
  · apply Ideal.span_le.mpr
    rintro p ⟨⟨j, b⟩, rfl⟩
    have h0 : diff (fun _ ↦ 0) (j, b) ∈ J :=
      (le_sup_right : G (fun _ ↦ 0) ≤ J) (Ideal.subset_span ⟨(j, b), rfl⟩)
    by_cases hi : h j = 0
    · exact (show diff h (j, b) = diff (fun _ ↦ 0) (j, b) by
        simp [fixedAddedLabelDifference, hi]) ▸ h0
    · have hh : h j = 1 := by
        generalize h j = k at hi ⊢
        fin_cases k <;> simp_all
      cases b
      · have hx : x₀ - x₁ ∈ J :=
          (le_sup_left : Ideal.span {x₀, x₁, y₀ - y₁} ≤ J)
            ((Ideal.span {x₀, x₁, y₀ - y₁}).sub_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
        convert (J).add_mem h0 hx using 1
        simp [fixedAddedLabelDifference, hh]
      · have hy : y₀ - y₁ ∈ J :=
          (le_sup_left : Ideal.span {x₀, x₁, y₀ - y₁} ≤ J) (Ideal.subset_span (by simp))
        convert (J).add_mem h0 hy using 1
        simp [fixedAddedLabelDifference, hh]

/-- If two fixed assignments send one distinguished label to different original
labels, their scheme intersection has the same equations whether the second
assignment cuts the first or the second original horizontal variable. -/
theorem fixedAssignmentOriginalCuts_sup_eq (h g : κ₀ → ι) (j₀ : κ₀)
    (hh : h j₀ = 0) (hg : g j₀ = 1) (i : ι) :
    H h 0 ⊔ H g i = J := by
  let I := H h 0 ⊔ H g i
  have hLeft : G h ≤ I := le_sup_right.trans le_sup_left
  have hRight : G g ≤ I := le_sup_right.trans le_sup_right
  have hHd (j : κ₀) (b : Bool) : diff h (j,b) ∈ I :=
    hLeft (Ideal.subset_span ⟨(j,b), rfl⟩)
  have hGd (j : κ₀) (b : Bool) : diff g (j,b) ∈ I :=
    hRight (Ideal.subset_span ⟨(j,b), rfl⟩)
  have hX₀ : x₀ ∈ I := (le_sup_left : H h 0 ≤ I)
    ((le_sup_left : Ideal.span {x₀} ≤ H h 0) (Ideal.mem_span_singleton_self _))
  have hDiffX : x₀ - x₁ ∈ I := by
    convert I.sub_mem (hGd j₀ false) (hHd j₀ false) using 1
    simp [fixedAddedLabelDifference, hh, hg]
  have hX₁ : x₁ ∈ I := by
    simpa only [sub_sub_cancel] using I.sub_mem hX₀ hDiffX
  have hDiffY : y₀ - y₁ ∈ I := by
    convert I.sub_mem (hGd j₀ true) (hHd j₀ true) using 1
    simp [fixedAddedLabelDifference, hh, hg]
  apply le_antisymm
  · exact sup_le (fixedAssignmentOriginalCut_le_common R κ₀ κ₁ h 0)
      (fixedAssignmentOriginalCut_le_common R κ₀ κ₁ g i)
  · apply sup_le
    · apply Ideal.span_le.mpr
      intro x hx
      rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx :
        x = x₀ ∨ x = x₁ ∨ x = y₀ - y₁) with rfl | rfl | rfl
      · exact hX₀
      · exact hX₁
      · exact hDiffY
    · apply Ideal.span_le.mpr
      rintro _ ⟨⟨j, b⟩, rfl⟩
      change diff (fun _ ↦ 0) (j, b) ∈ I
      by_cases he : h j = 0
      · simpa [fixedAddedLabelDifference, he] using hHd j b
      · have ho : h j = 1 := by
          generalize h j = k at he ⊢
          fin_cases k <;> simp_all
        cases b
        · convert I.sub_mem (hHd j false) (I.sub_mem hX₀ hX₁) using 1
          simp [fixedAddedLabelDifference, ho]
        · convert I.sub_mem (hHd j true) hDiffY using 1
          simp [fixedAddedLabelDifference, ho]

section RotatedSpecial

variable (K : Type*) [Field K] (earlier free : Type*) [Fintype earlier]

/-- Haiman's scheme-theoretic rank-two comparison (144)–(149), with all earlier
labels and the distinguished label placed in the fixed group. -/
theorem rotatedSpecial_intersection_rankTwo :
    fixedAssignmentOriginalCut K (Fin 2) (earlier ⊕ Unit) free
        (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) 0 ⊔
      fixedAssignmentOriginalCut K (Fin 2) (earlier ⊕ Unit) free
        (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) 1 =
    fixedAssignmentOriginalCut K (Fin 2) (earlier ⊕ Unit) free
        (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) 0 ⊔
      arrangementIdeal K (Fin 2) ((earlier ⊕ Unit) ⊕ free) 1 {0} (prefixFromLeft (earlier ⊕ Unit) free) := by
  rw [splitSingleOriginalIdeal_eq_sup]
  change fixedAssignmentOriginalCut K (Fin 2) (earlier ⊕ Unit) free
      (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) 0 ⊔
    fixedAssignmentOriginalCut K (Fin 2) (earlier ⊕ Unit) free
      (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) 1 =
    fixedAssignmentOriginalCut K (Fin 2) (earlier ⊕ Unit) free
      (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) 0 ⊔
    fixedAssignmentOriginalCut K (Fin 2) (earlier ⊕ Unit) free (fun _ ↦ 1) 0
  exact (fixedAssignmentOriginalCuts_sup_eq K (earlier ⊕ Unit) free _ _ (Sum.inr ()) rfl rfl 1).trans
    (fixedAssignmentOriginalCuts_sup_eq K (earlier ⊕ Unit) free _ _ (Sum.inr ()) rfl rfl 0).symm

end RotatedSpecial

end RankTwo
end QtSelection.Geometry.Polygraph
