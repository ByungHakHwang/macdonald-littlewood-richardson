import QtSelection.Geometry.Polygraph.AllHorizontalCoordinates
import QtSelection.Geometry.Polygraph.FixedAssignments
import QtSelection.Geometry.Polygraph.RankTwoRelations
import Mathlib.RingTheory.Ideal.Colon

/-!
# The two-point radical after cutting the first original and one added horizontal coordinate

This is the basic intersection calculation in Haiman's Lemma 4.6.7.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

private theorem ideal_eq_sup_span_inf_of_mul {S : Type*} [CommRing S] {I J : Ideal S}
    (z : S) (hIJ : I ≤ J) (hReg : ∀ p, z * p ∈ J → p ∈ J)
    (hMul : ∀ p ∈ J, z * p ∈ I) : I = (I ⊔ Ideal.span {z}) ⊓ J := by
  apply le_antisymm (le_inf le_sup_left hIJ)
  intro p hp
  obtain ⟨v, hv, w, hw, hpEq⟩ := Submodule.mem_sup.mp hp.1
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hw
  have hm : z * u ∈ J := by
    have hs := J.sub_mem hp.2 (hIJ hv)
    rw [← hpEq, add_sub_cancel_left] at hs
    exact hs
  exact hpEq ▸ I.add_mem hv (hMul u (hReg u hm))

private theorem preimage_eq_sup_ker_of_map {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (hf : Function.Surjective f) (I : Ideal S) (J : Ideal T)
    (h : I.map f = J) : J.comap f = I ⊔ RingHom.ker f := by
  rw [← h, Ideal.comap_map_of_surjective f hf, RingHom.ker_eq_comap_bot]

variable (K : Type*) [Field K] (κ : Type*)

local notation "ι" => Fin 2
local notation "κ'" => Unit ⊕ κ
local notation "A" => CoordinateRing K ι κ'
local notation "B" => CoordinateRing K ι κ
local notation "q" => Ideal.Quotient.mk (relations K ι κ')
local notation "qB" => Ideal.Quotient.mk (relations K ι κ)
local notation "t" => (Sum.inl () : κ')

private def xCoord (s : ι) : A := q (x K κ' s)
private def yCoord (s : ι) : A := q (y K κ' s)
private def aCoord (j : κ') : A := q (a K j)
private def bCoord (j : κ') : A := q (b K j)

local notation "I" => Ideal.span ({xCoord K κ 0, aCoord K κ t} : Set A)
local notation "z" => bCoord K κ t - yCoord K κ 0
local notation "J" => allHorizontalCoordinatesIdeal K ι κ'
local notation "J₁" => allHorizontalCoordinatesIdeal K ι κ

private def fixedAt (s : ι) : A →ₐ[K] B := fixAddedLabels K ι Unit κ (fun _ ↦ s)

@[simp]
private theorem fixedAt_xCoord (s j : ι) : fixedAt K κ s (xCoord K κ j) = qB (x K κ j) := by
  simp [fixedAt, xCoord, fixedAddedSubstitution]

@[simp]
private theorem fixedAt_yCoord (s j : ι) : fixedAt K κ s (yCoord K κ j) = qB (y K κ j) := by
  simp [fixedAt, yCoord, fixedAddedSubstitution]

@[simp]
private theorem fixedAt_aCoord_distinguished (s : ι) : fixedAt K κ s (aCoord K κ t) = qB (x K κ s) := by
  simp [fixedAt, aCoord, fixedAddedSubstitution]

@[simp]
private theorem fixedAt_bCoord_distinguished (s : ι) : fixedAt K κ s (bCoord K κ t) = qB (y K κ s) := by
  simp [fixedAt, bCoord, fixedAddedSubstitution]

@[simp]
private theorem fixedAt_aCoord_retained (s : ι) (j : κ) :
    fixedAt K κ s (aCoord K κ (Sum.inr j)) = qB (a K j) := by
  simp [fixedAt, aCoord, fixedAddedSubstitution]

private theorem fixedAt_surjective (s : ι) : Function.Surjective (fixedAt K κ s).toRingHom :=
  (fixAddedLabels_leftInverse K ι Unit κ (fun _ ↦ s)).surjective

private theorem fixedAt_ker (s : ι) : RingHom.ker (fixedAt K κ s).toRingHom =
    Ideal.span ({aCoord K κ t - xCoord K κ s, bCoord K κ t - yCoord K κ s} : Set A) := by
  rw [fixedAt, fixAddedLabels_ker, fixedAddedLabelIdeal]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨u, b⟩, rfl⟩
    cases u
    cases b <;> simp [fixedAddedLabelDifference, aCoord, bCoord, xCoord, yCoord]
  · intro hp
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp :
      p = aCoord K κ t - xCoord K κ s ∨ p = bCoord K κ t - yCoord K κ s) with h | h
    · exact ⟨((), false), h.symm⟩
    · exact ⟨((), true), h.symm⟩

private theorem fixedAt_map_all (s : ι) : (J).map (fixedAt K κ s).toRingHom = J₁ := by
  rw [allHorizontalCoordinatesIdeal, Ideal.map_span, allHorizontalCoordinatesIdeal]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨i | (u | j), rfl⟩, rfl⟩
    · exact ⟨.inl i, fixedAt_xCoord K κ s i |>.symm⟩
    · cases u
      exact ⟨.inl s, fixedAt_aCoord_distinguished K κ s |>.symm⟩
    · exact ⟨.inr j, fixedAt_aCoord_retained K κ s j |>.symm⟩
  · rintro ⟨i | j, rfl⟩
    · exact ⟨_, ⟨.inl i, rfl⟩, fixedAt_xCoord K κ s i⟩
    · exact ⟨_, ⟨.inr (.inr j), rfl⟩, fixedAt_aCoord_retained K κ s j⟩

private theorem fixedAt_map_twoHorizontal :
    (I).map (fixedAt K κ 0).toRingHom = Ideal.span ({qB (x K κ 0)} : Set B) := by
  rw [Ideal.map_span]
  congr 1
  ext p
  simp [Set.image_insert_eq, fixedAt_xCoord, fixedAt_aCoord_distinguished]

private theorem fixedAt_comap_first : (Ideal.span {qB (x K κ 0)}).comap (fixedAt K κ 0).toRingHom =
    I ⊔ Ideal.span {z} := by
  rw [preimage_eq_sup_ker_of_map _ (fixedAt_surjective K κ 0) _ _ (fixedAt_map_twoHorizontal K κ), fixedAt_ker]
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Ideal.span_le.mpr
    intro p hp
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp :
      p = aCoord K κ t - xCoord K κ 0 ∨ p = z) with rfl | rfl
    · exact (le_sup_left : I ≤ I ⊔ Ideal.span {z})
        ((I).sub_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
    · exact (le_sup_right : Ideal.span {z} ≤ I ⊔ Ideal.span {z}) (Ideal.mem_span_singleton_self _)
  · apply sup_le le_sup_left
    rw [Ideal.span_singleton_le_iff_mem]
    exact (le_sup_right : Ideal.span {aCoord K κ t - xCoord K κ 0, z} ≤
      I ⊔ Ideal.span {aCoord K κ t - xCoord K κ 0, z}) (Ideal.subset_span (by simp))

private theorem fixedAt_comap_second : (J₁).comap (fixedAt K κ 1).toRingHom =
    J ⊔ Ideal.span ({bCoord K κ t - yCoord K κ 1} : Set A) := by
  rw [preimage_eq_sup_ker_of_map _ (fixedAt_surjective K κ 1) _ _ (fixedAt_map_all K κ 1), fixedAt_ker]
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Ideal.span_le.mpr
    intro p hp
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp :
      p = aCoord K κ t - xCoord K κ 1 ∨ p = bCoord K κ t - yCoord K κ 1) with rfl | rfl
    · exact (le_sup_left : J ≤ J ⊔ Ideal.span {bCoord K κ t - yCoord K κ 1})
        ((J).sub_mem (Ideal.subset_span ⟨.inr t, rfl⟩) (Ideal.subset_span ⟨.inl 1, rfl⟩))
    · exact (le_sup_right : Ideal.span {bCoord K κ t - yCoord K κ 1} ≤
        J ⊔ Ideal.span {bCoord K κ t - yCoord K κ 1}) (Ideal.mem_span_singleton_self _)
  · apply sup_le le_sup_left
    rw [Ideal.span_singleton_le_iff_mem]
    exact (le_sup_right : Ideal.span {aCoord K κ t - xCoord K κ 1, bCoord K κ t - yCoord K κ 1} ≤
      J ⊔ Ideal.span {aCoord K κ t - xCoord K κ 1, bCoord K κ t - yCoord K κ 1})
        (Ideal.subset_span (by simp))

private theorem fixedAt_one_mul_mem_of_mem (p : A) (hp : z * p ∈ (J₁).comap (fixedAt K κ 1).toRingHom) :
    p ∈ (J₁).comap (fixedAt K κ 1).toRingHom := by
  change fixedAt K κ 1 (z * p) ∈ J₁ at hp
  change fixedAt K κ 1 p ∈ J₁
  rw [allHorizontalCoordinatesIdeal_eq_iInf] at hp ⊢
  apply Ideal.mem_iInf.mpr
  intro f
  have hh : allHorizontalSectionEval K ι κ f (fixedAt K κ 1 (z * p)) = 0 := Ideal.mem_iInf.mp hp f
  have hDiff : X (1, true) - X (0, true) ≠ (0 : OrderedRing K ι) :=
    sub_ne_zero.mpr (fun he ↦ (by decide : (1 : ι) ≠ 0) (congrArg Prod.fst (X_injective he)))
  have he : allHorizontalSectionEval K ι κ f (fixedAt K κ 1 z) = X (1, true) - X (0, true) := by
    simp [allHorizontalSectionEval, eraseAllOrderedHorizontal]
  rw [map_mul, map_mul, he, mul_eq_zero] at hh
  exact hh.resolve_left hDiff

private theorem xCoord_zero_mem : xCoord K κ 0 ∈ I := Ideal.subset_span (by simp)

private theorem distinguished_aCoord_mem : aCoord K κ t ∈ I := Ideal.subset_span (by simp)

private theorem firstIdeal_le_second : I ≤ (J₁).comap (fixedAt K κ 1).toRingHom := by
  rw [fixedAt_comap_second]
  apply le_trans _ le_sup_left
  apply Ideal.span_le.mpr
  intro p hp
  rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp :
    p = xCoord K κ 0 ∨ p = aCoord K κ t) with rfl | rfl
  · exact Ideal.subset_span ⟨.inl 0, rfl⟩
  · exact Ideal.subset_span ⟨.inr t, rfl⟩

private theorem multiply_vertical_difference_x_one : z * xCoord K κ 1 ∈ I := by
  have hRel := Ideal.Quotient.eq_zero_iff_mem.mpr
    (relationProduct_mem_relations K κ' t true false)
  change q ((b K t - y K κ' 0) * (a K t - x K κ' 1)) = 0 at hRel
  rw [map_mul, map_sub, map_sub, ← bCoord, ← yCoord, ← aCoord, ← xCoord, mul_sub] at hRel
  rw [← sub_eq_zero.mp hRel]
  exact (I).mul_mem_left _ (distinguished_aCoord_mem K κ)

private theorem multiply_vertical_difference_a (j : κ') : z * aCoord K κ j ∈ I := by
  have hRel := Ideal.Quotient.eq_zero_iff_mem.mpr (relationDeterminant_mem_relations K κ' j t)
  rw [relationDeterminant_eq_cross, map_sub, map_mul, map_sub, map_sub, map_mul, map_sub, map_sub,
    ← aCoord, ← aCoord, ← bCoord, ← bCoord, ← xCoord, ← yCoord] at hRel
  have h := (I).mul_mem_right (bCoord K κ j - yCoord K κ 0)
    ((I).sub_mem (distinguished_aCoord_mem K κ) (xCoord_zero_mem K κ))
  rw [← sub_eq_zero.mp hRel] at h
  convert (I).add_mem h ((I).mul_mem_right z (xCoord_zero_mem K κ)) using 1
  ring

private theorem multiply_vertical_difference_b : z * (bCoord K κ t - yCoord K κ 1) = 0 := by
  have hRel := Ideal.Quotient.eq_zero_iff_mem.mpr (relationProduct_mem_relations K κ' t true true)
  change q ((b K t - y K κ' 0) * (b K t - y K κ' 1)) = 0 at hRel
  simpa only [map_mul, map_sub, bCoord, yCoord] using hRel

private theorem second_mul_le_first (p : A) (hp : p ∈ (J₁).comap (fixedAt K κ 1).toRingHom) : z * p ∈ I := by
  let C := (I).colon (Ideal.span {z})
  suffices h : (J₁).comap (fixedAt K κ 1).toRingHom ≤ C from
    mul_comm p z ▸ (Ideal.mem_colon_span_singleton.mp (h hp))
  rw [fixedAt_comap_second]
  apply sup_le
  · apply Ideal.span_le.mpr
    rintro _ ⟨i | j, rfl⟩
    · change xCoord K κ i ∈ C
      rw [Ideal.mem_colon_span_singleton, mul_comm]
      fin_cases i
      · exact (I).mul_mem_left _ (xCoord_zero_mem K κ)
      · exact multiply_vertical_difference_x_one K κ
    · change aCoord K κ j ∈ C
      rw [Ideal.mem_colon_span_singleton, mul_comm]
      exact multiply_vertical_difference_a K κ j
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_colon_span_singleton, mul_comm, multiply_vertical_difference_b]
    exact (I).zero_mem

/-- The two-coordinate cut is the exact intersection of its two assignment cuts. -/
theorem distinguishedHorizontalIdeal_eq_inf :
    I = (Ideal.span {qB (x K κ 0)}).comap (fixedAt K κ 0).toRingHom ⊓
      (J₁).comap (fixedAt K κ 1).toRingHom := by
  rw [fixedAt_comap_first]
  exact ideal_eq_sup_span_inf_of_mul z (firstIdeal_le_second K κ)
    (fixedAt_one_mul_mem_of_mem K κ) (second_mul_le_first K κ)

/-- The base rank-two cut in Haiman's Lemma 4.6.7 is reduced. -/
theorem distinguishedHorizontalIdeal_isRadical :
    (Ideal.span ({q (x K κ' 0), q (a K t)} : Set A)).IsRadical := by
  change (I).IsRadical
  rw [distinguishedHorizontalIdeal_eq_inf]
  exact ((coordinateRingHorizontalPrincipal_isRadical K ι κ (.inl 0)).comap _).inf
    ((allHorizontalCoordinatesIdeal_isRadical K ι κ).comap _)

end QtSelection.Geometry.Polygraph.RankTwo
