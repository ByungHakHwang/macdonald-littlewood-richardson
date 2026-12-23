import QtSelection.Geometry.Polygraph.HorizontalDegreeModule
import QtSelection.Geometry.Polygraph.MiddlePrefixKernelComparison

/-!
# Horizontal representatives of the middle prefix kernel
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

section DegreeCuts

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing K ι κ
local notation "B" => OrderedRing K ι
local notation "w" => orderedAxisWeight ι horizontalDegreeWeight

private theorem orderedComponent_eraseHorizontal (T : Finset ι) (d : ℕ) (a : B) :
    weightedHomogeneousComponent w d (eraseHorizontal K ι T a) =
      eraseHorizontal K ι T (weightedHomogeneousComponent w d a) := by
  apply weightedHomogeneousComponent_ringHom w w (eraseHorizontal K ι T).toRingHom
  · intro c
    change (eraseHorizontal K ι T (C c)).IsWeightedHomogeneous w 0
    rw [show eraseHorizontal K ι T (C c) = C c from (eraseHorizontal K ι T).commutes c]
    exact isWeightedHomogeneous_C _ _
  · rintro ⟨i, b⟩
    cases b with
    | false =>
      change (eraseHorizontal K ι T (X (i, false))).IsWeightedHomogeneous w (w (i, false))
      rw [eraseHorizontal_horizontal]
      split_ifs
      · exact isWeightedHomogeneous_zero _ _ _
      · exact isWeightedHomogeneous_X _ _ _
    | true =>
      change (eraseHorizontal K ι T (X (i, true))).IsWeightedHomogeneous w (w (i, true))
      rw [eraseHorizontal_vertical]
      exact isWeightedHomogeneous_X _ _ _

/-- Each assignment-family cut is preserved by the horizontal projections. -/
theorem horizontalDegreeProjection_mem_assignmentFamilyCutIdeal
    (F : Set (κ → ι)) (c : ι ⊕ κ) (d : ℕ) {a : A}
    (ha : a ∈ assignmentFamilyCutIdeal K ι κ F c) :
    horizontalDegreeProjection K ι κ d a ∈ assignmentFamilyCutIdeal K ι κ F c := by
  rw [mem_assignmentFamilyCutIdeal_iff] at ha ⊢
  intro f
  change eraseHorizontal K ι {sectionHorizontalLabel ι κ f.val c}
    (restrict K ι κ f.val (coordinateRingHomogeneousComponent K ι κ horizontalDegreeWeight d a)) = 0
  rw [restrict_coordinateRingHomogeneousComponent, ← orderedComponent_eraseHorizontal K ι, ha f, map_zero]

end DegreeCuts

section Kernel

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "I₀" => arrangementIdeal K ι κ 1 (Singleton.singleton i : Finset ι) earlier
local notation "I₁" => arrangementIdeal K ι κ 1 (Singleton.singleton i : Finset ι) (insert t earlier)
local notation "Z₀" => middlePrefixNewComponentIdeal K ι κ i earlier t
local notation "Zsmall" => middlePrefixSmallerSpecialIdeal K ι κ i earlier t
local notation "Zlarge" => middlePrefixLargerSpecialIdeal K ι κ earlier t
local notation "J" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk I₀) I₁))
local notation "J'" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk Zlarge) Zsmall))
local notation "e" => middlePrefixKernelEquiv K ι κ i earlier t hPair ht
local notation "f" => middlePrefixIdealToNewComponent K ι κ i earlier t
local notation "g" => middlePrefixSpecialIdealToNewComponent K ι κ i earlier t
set_option hygiene true

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [LinearOrder ι]
  [Finite κ] [DecidableEq κ]
variable (i : ι) (earlier : Finset κ) (t : κ)

variable (hPair : ∃ l r : ι, l < r) (ht : t ∉ earlier)

/-- A homogeneous representative of a vector in the special kernel gives
a homogeneous representative of the corresponding vector in the actual kernel. -/
theorem middlePrefixKernelEquiv_symm_exists_homogeneousRepresentative
    [Module.Projective V J] [Module.Projective V J']
    (d : ℕ) (y : J') (b : horizontalDegreeModule K ι κ d)
    (hb : Ideal.Quotient.mk Zlarge b.val = y.val) :
    ∃ a : horizontalDegreeModule K ι κ d, Ideal.Quotient.mk I₀ a.val = ((e).symm y).val := by
  let x := (e).symm y
  have hx : x.val ∈ (I₁).map (Ideal.Quotient.mk I₀) := x.property
  obtain ⟨a, ha, he⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I₀)
    Ideal.Quotient.mk_surjective).mp hx
  have hfa : (f x).val = Ideal.Quotient.mk Z₀ a := by
    change (quotientInfImageEquivOfEq V A I₁ Z₀ I₀
      (earlierPrefix_arrangementIdeal_eq_inf K ι κ i earlier t) x).val = _
    rw [quotientInfImageEquivOfEq_val, ← he, Ideal.Quotient.factorₐ_apply_mk]
  have hgb : (g y).val = Ideal.Quotient.mk Z₀ b.val := by
    change (quotientInfImageEquivOfEq V A Zsmall Z₀ Zlarge
      (largerSpecialIdeal_eq_inf K ι κ i earlier t) y).val = _
    rw [quotientInfImageEquivOfEq_val, ← hb, Ideal.Quotient.factorₐ_apply_mk]
  have heq : (g ((e) x)).val = (f x).val := by
    change (g ((g).symm ((LinearEquiv.ofEq _ _ (middlePrefixImages_eq K ι κ i earlier t hPair ht)) (f x)))).val = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply]
  change (g ((e) ((e).symm y))).val = (f x).val at heq
  rw [LinearEquiv.apply_symm_apply, hgb, hfa] at heq
  have hDiff : a - b.val ∈ Z₀ := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
  let a₀ := horizontalDegreeProjection K ι κ d a
  have hProj : a₀ - b.val ∈ Z₀ := by
    have h := horizontalDegreeProjection_mem_assignmentFamilyCutIdeal K ι κ _ _ d hDiff
    rwa [map_sub, (mem_horizontalDegreeModule K ι κ d b.val).mp b.property] at h
  let w₀ : horizontalDegreeModule K ι κ d := ⟨a₀, horizontalDegreeProjection_mem K ι κ d a⟩
  refine ⟨w₀, ?_⟩
  have ha₀ : a₀ ∈ I₁ := horizontalDegreeProjection_mem_arrangementIdeal K ι κ 1 {i} (insert t earlier) d ha
  let x₀ : J := ⟨Ideal.Quotient.mk I₀ a₀, Ideal.mem_map_of_mem _ ha₀⟩
  have he₀ : x₀ = x := by
    apply (f).injective
    apply Subtype.ext
    rw [hfa]
    change (quotientInfImageEquivOfEq V A I₁ Z₀ I₀
      (earlierPrefix_arrangementIdeal_eq_inf K ι κ i earlier t) x₀).val = _
    rw [quotientInfImageEquivOfEq_val]
    change Ideal.Quotient.mk Z₀ a₀ = Ideal.Quotient.mk Z₀ a
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hProj
    rw [map_sub, heq, sub_eq_zero] at hz
    exact hz
  exact congrArg Subtype.val he₀

end Kernel

end QtSelection.Geometry.Polygraph
