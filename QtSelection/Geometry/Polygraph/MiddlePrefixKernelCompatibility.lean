import QtSelection.Geometry.Polygraph.ArrangementCyclicShift
import QtSelection.Geometry.Polygraph.MiddlePrefixKernelComparison

/-!
# Common prefix cuts on the middle kernel

The cyclic deletion identities describe the cut imposed on the successive
prefix kernel in terms of an ideal with one fewer added label. The global
kernel comparison carries that cut to the nested special arrangement.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix mem_labelPrefix prefixArrangementIdeal)

variable (K : Type*) [Field K] (n l : ℕ) (t : Fin (l + 1))

local notation "ι" => Fin (n + 1)
local notation "κ" => Fin (l + 1)
local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "earlier" => labelPrefix (l + 1) t.val
local notation "I" => prefixArrangementIdeal K (n + 1) (l + 1)
local notation "I'" => prefixArrangementIdeal K (n + 1) l
local notation "I₀" => arrangementIdeal K ι κ 1 (Singleton.singleton 0 : Finset ι) earlier
local notation "I₁" => arrangementIdeal K ι κ 1 (Singleton.singleton 0 : Finset ι) (insert t earlier)
local notation "Zsmall" => middlePrefixSmallerSpecialIdeal K ι κ 0 earlier t
local notation "Zlarge" => middlePrefixLargerSpecialIdeal K ι κ earlier t
local notation "J" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk I₀) I₁))
local notation "J'" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk Zlarge) Zsmall))
local notation "φ" => AlgHom.toRingHom (cyclicDeleteAlgHom (n := n) K t)

private theorem earlier_eq_prefixArrangement : I₀ = I 1 1 t.val := by
  unfold prefixArrangementIdeal
  rw [labelPrefix_one_eq_zero]

private theorem next_eq_prefixArrangement : I₁ = I 1 1 (t.val + 1) := by
  unfold prefixArrangementIdeal
  rw [labelPrefix_one_eq_zero, middlePrefix_insert_earlier_eq]

/-- A cut on the successive kernel is the reduced extension of the
corresponding cut with the distinguished added label deleted. -/
theorem middlePrefix_mem_radicalSup_image_iff_cyclicDelete (m r k : ℕ)
    (hr : 0 < r) (hrn : r ≤ n + 1) (x : J) :
    let B := (I' (if t.val < k then m else m - 1) (r - 1) (deletedPrefixLength t k)).map φ
    x.val ∈ (I m r k ⊔ I₀).radical.map (Ideal.Quotient.mk I₀) ↔
      x.val ∈ (B ⊔ I₀).radical.map (Ideal.Quotient.mk I₀) := by
  let B := (I' (if t.val < k then m else m - 1) (r - 1) (deletedPrefixLength t k)).map φ
  change x.val ∈ (I m r k ⊔ I₀).radical.map (Ideal.Quotient.mk I₀) ↔
    x.val ∈ (B ⊔ I₀).radical.map (Ideal.Quotient.mk I₀)
  have hEq : (I₁ ⊓ (I m r k ⊔ I₀)).radical = (I₁ ⊓ (B ⊔ I₀)).radical := by
    rw [earlier_eq_prefixArrangement K n l t, next_eq_prefixArrangement K n l t]
    by_cases hk : t.val < k
    · simpa only [B, deletedPrefixLength, ite_eq_left hk] using
        radical_prefixArrangement_cyclicShift_after K t m r k hr hrn hk
    · simpa only [B, deletedPrefixLength, ite_eq_right hk] using
        radical_prefixArrangement_cyclicShift_before K t m r k hr hrn (Nat.le_of_not_gt hk)
  have hx : x.val ∈ (I₁).map (Ideal.Quotient.mk I₀) := x.property
  obtain ⟨a, ha, he⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I₀)
    Ideal.Quotient.mk_surjective).mp hx
  have hmem : a ∈ (I₁).radical := Ideal.le_radical ha
  have h := congrArg (fun L : Ideal A ↦ a ∈ L) hEq
  rw [Ideal.radical_inf, Ideal.radical_inf, Ideal.mem_inf, Ideal.mem_inf, and_iff_right hmem,
    and_iff_right hmem] at h
  rw [← he, quotient_mk_mem_radicalSup_image_iff, quotient_mk_mem_radicalSup_image_iff, h]

/-- Under the global kernel equivalence, the actual prefix cut becomes the
reduced extension of the cyclically deleted cut on the larger special arrangement. -/
theorem middlePrefixKernelEquiv_mem_prefix (hPair : ∃ i j : ι, i < j)
    [Module.Projective V J] [Module.Projective V J'] (m r k : ℕ)
    (hr : 0 < r) (hrn : r ≤ n + 1) (x : J) :
    let B := (I' (if t.val < k then m else m - 1) (r - 1) (deletedPrefixLength t k)).map φ
    x.val ∈ (I m r k ⊔ I₀).radical.map (Ideal.Quotient.mk I₀) ↔
      (middlePrefixKernelEquiv K ι κ 0 earlier t hPair (middlePrefix_not_mem_earlier t) x).val ∈
        (B ⊔ Zlarge).radical.map (Ideal.Quotient.mk Zlarge) :=
  (middlePrefix_mem_radicalSup_image_iff_cyclicDelete K n l t m r k hr hrn x).trans
    (middlePrefixKernelEquiv_mem_radicalSup_image K ι κ 0 earlier t hPair (middlePrefix_not_mem_earlier t) _ x)

end QtSelection.Geometry.Polygraph
