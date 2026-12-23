import QtSelection.Geometry.Polygraph.ArrangementTorsionFree
import QtSelection.Geometry.Polygraph.FreeFromLocalSplitting
import QtSelection.Geometry.Polygraph.MiddlePrefixComponents
import QtSelection.Geometry.Polygraph.MiddlePrefixMultiplication
import QtSelection.Geometry.Polygraph.OneCollisionRadical
import QtSelection.Geometry.Polygraph.VerticalOrderedLocalization
import QtSelection.Geometry.Polygraph.VerticalPrimeOpen

/-!
# Freeness of the earlier prefix quotient

Haiman's first step in Lemma 4.10.7 combines the principal added-coordinate
ideal and the reduced cut by that coordinate. Haiman's Lemma 4.6.8 identifies the
principal ideal with its radical after localization at vertical height one.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing K ι κ
local notation "B" => OrderedRing K ι
local notation "V" => VerticalRing K ι
local notation "a" t:max => additionalCoordinate K ι κ (t, false)
local notation "I" => arrangementIdeal K ι κ 1 (Singleton.singleton i : Finset ι) earlier
local notation "J" => arrangementIdeal K ι κ 1 (Singleton.singleton i : Finset ι) (insert t earlier)
local notation "Q" => (A ⧸ I)
local notation "q" => Ideal.Quotient.mk I
local notation "cutIdeal" => (Ideal.span ({q (a t)} : Set Q))
local notation "ambientCut" => (I ⊔ Ideal.span ({a t} : Set A))
local notation "prefixKernel" => (Submodule.restrictScalars V (Ideal.map q J : Ideal Q))
set_option hygiene true

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι] [DecidableEq κ]
  [Finite ι] [Finite κ] [Nontrivial ι]

variable (i : ι) (earlier : Finset κ) (t : κ)

omit [DecidableEq κ] [Finite ι] [Finite κ] [Nontrivial ι] in
private theorem map_ambientCut_eq :
    (ambientCut).map q = cutIdeal := by
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Set.image_singleton]

omit [DecidableEq ι] [DecidableEq κ] [Finite ι] [Finite κ] in
private theorem exists_pair_containing_vertical_collisions {p : V} (hp : Prime p) :
    ∃ l r : ι, l ≠ r ∧ ∀ ⦃u v : ι⦄, u ≠ v →
      (p ∣ (X u - X v : V)) → (u = l ∧ v = r) ∨ (u = r ∧ v = l) := by
  classical
  by_cases h : ∃ l r : ι, l ≠ r ∧ (p ∣ (X l - X r : V))
  · obtain ⟨l, r, hlr, hpairs⟩ := h
    refine ⟨l, r, hlr, fun u v huv hdiv ↦ ?_⟩
    have he := hp.associated_of_dvd (verticalDifference_prime K hlr) hpairs
    rcases verticalDifference_samePair_of_dvd K hlr huv (he.dvd_dvd.2.trans hdiv) with hl | hr
    · exact Or.inl hl
    · exact Or.inr hr
  · obtain ⟨l, r, hlr⟩ := exists_pair_ne ι
    exact ⟨l, r, hlr, fun u v huv hdiv ↦ (h ⟨u, v, huv, hdiv⟩).elim⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra

omit [DecidableEq κ] in
/-- The radical of the distinguished cut agrees with the principal cut after
clearing a vertical denominator away from any prescribed prime divisor. -/
theorem middlePrefix_cut_clears_away_from_prime (ht : t ∉ earlier)
    {p : V} (hp : Prime p) (x : Q) (hx : x ∈ (cutIdeal).radical) :
    ∃ s : V, ¬ p ∣ s ∧ s • x ∈ cutIdeal := by
  classical
  let P : Ideal V := Ideal.span {p}
  let : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let D := P.primeCompl
  let D' := orderedVerticalSubmonoid K ι D
  let S := Localization D'
  let U := S ⊗[B] A
  let : CommRing U := Algebra.TensorProduct.instCommRing
  obtain ⟨l, r, hlr, hPairs⟩ := exists_pair_containing_vertical_collisions K ι hp
  let e := splitOriginalPair l r hlr
  let group := oneActiveGrouping {j : ι // j ≠ l ∧ j ≠ r} (Fin 2) ∘ e
  have hSeparated : ∀ ⦃u v : ι⦄, group u ≠ group v →
      IsUnit (algebraMap B S (X (u, true) - X (v, true))) := by
    intro u v hGroup
    have huv : u ≠ v := fun h ↦ hGroup (congrArg group h)
    have hPair : group l = group r := by
      change oneActiveGrouping {j : ι // j ≠ l ∧ j ≠ r} (Fin 2) (splitOriginalPair l r hlr l) =
        oneActiveGrouping {j : ι // j ≠ l ∧ j ≠ r} (Fin 2) (splitOriginalPair l r hlr r)
      rw [splitOriginalPair_left, splitOriginalPair_right]
      rfl
    have hn : ¬ p ∣ (X u - X v : V) := by
      intro hs
      rcases hPairs huv hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hGroup hPair
      · exact hGroup hPair.symm
    let s : D := ⟨X u - X v, fun hm ↦ hn (Ideal.mem_span_singleton.mp hm)⟩
    apply IsLocalization.map_units S
      (⟨X (u, true) - X (v, true), Submonoid.mem_map.mpr ⟨s.val, s.property, by simp [s]⟩⟩ : D')
  have hRad := oneCollision_singleOriginal_sup_added_isRadical K ι κ _ e S D'
    hSeparated i earlier t ht
  let : IsLocalization (Algebra.algebraMapSubmonoid A D) U :=
    orderedVerticalSubmonoid_map K ι κ D ▸ IsLocalization.tensorRight (S := A) S D'
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hMap := map_ambientCut_eq K ι κ i earlier t
  have hPre : (cutIdeal).comap q = ambientCut := by
    rw [← hMap, Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
      ← RingHom.ker, Ideal.mk_ker, sup_eq_left.mpr le_sup_left]
  have hy : y ∈ (ambientCut).radical := by
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
    rw [← map_pow] at hn
    exact Ideal.mem_radical_iff.mpr ⟨n, hPre ▸ hn⟩
  have hLoc : algebraMap A U y ∈ (ambientCut).map (algebraMap A U) := by
    have hRad' : ((ambientCut).map (algebraMap A U)).IsRadical := hRad
    have hy' : algebraMap A U y ∈ (ambientCut).radical.map (algebraMap A U) :=
      Ideal.mem_map_of_mem (algebraMap A U) hy
    rw [IsLocalization.map_radical (S := U) (Algebra.algebraMapSubmonoid A D), hRad'.radical] at hy'
    exact hy'
  obtain ⟨d, hd, hdy⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Algebra.algebraMapSubmonoid A D) U ambientCut y).mp hLoc
  obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hd
  refine ⟨s, fun h ↦ hs (Ideal.mem_span_singleton.mpr h), ?_⟩
  have hMem := Ideal.mem_map_of_mem q hdy
  rw [hMap] at hMem
  change (Ideal.Quotient.mkₐ V I) (s • y) ∈ cutIdeal at hMem
  rwa [map_smul] at hMem

/-- Freeness of the earlier quotient from the later quotient and the reduced
special preimage, using the height-one comparison of the two cuts. -/
theorem middlePrefix_quotient_free (ht : t ∉ earlier)
    (hLater : Module.Free V (A ⧸ J))
    (hCut : Module.Free V (A ⧸ (ambientCut).radical)) :
    Module.Free V Q := by
  let : CommRing Q := Ideal.Quotient.commRing I
  let cutRad : Ideal Q := Ideal.radical (cutIdeal)
  let C₀ : Submodule V Q := (cutIdeal).restrictScalars V
  let C₁ : Submodule V Q := cutRad.restrictScalars V
  let bLater := @Module.Free.chooseBasis V (A ⧸ J) _ _ _ hLater
  let bPrincipal := bLater.map (arrangementAdditionalMultiplicationEquiv K ι κ 1 {i} earlier t)
  have hMap := map_ambientCut_eq K ι κ i earlier t
  have hMapRad : (ambientCut).radical.map q = (cutIdeal).radical := by
    rw [Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective, hMap]
    rw [Ideal.mk_ker]
    exact le_sup_left
  let e : (Q ⧸ C₁) ≃ₗ[V] (A ⧸ (ambientCut).radical) := by
    change (Q ⧸ (cutIdeal).radical) ≃ₗ[V] (A ⧸ (ambientCut).radical)
    rw [← hMapRad]
    exact (DoubleQuot.quotQuotEquivQuotOfLEₐ V
      (le_sup_left.trans Ideal.le_radical : I ≤ (ambientCut).radical)).toLinearEquiv
  let bCut := (@Module.Free.chooseBasis V (A ⧸ (ambientCut).radical) _ _ _ hCut).map e.symm
  have hSurj := C₁.mkQ_surjective
  choose v hv using fun j ↦ hSurj (bCut j)
  let : Module.IsTorsionFree V Q := arrangementIdeal_quotient_isTorsionFree K ι κ 1 {i} earlier
  have hClear (p : V) (hp : Prime p) (x : Q) (hx : x ∈ C₁) :
      ∃ s : V, ¬ p ∣ s ∧ s • x ∈ C₀ :=
    middlePrefix_cut_clears_away_from_prime K ι κ i earlier t ht hp x hx
  have hGeneric (x : Q) (hx : x ∈ C₁) : ∃ s : V, s ≠ 0 ∧ s • x ∈ C₀ := by
    obtain ⟨l, r, hlr⟩ := exists_pair_ne ι
    obtain ⟨s, hs, hmem⟩ := hClear _ (verticalDifference_prime K hlr) x hx
    exact ⟨s, fun hs₀ ↦ hs (hs₀.symm ▸ dvd_zero _), hmem⟩
  exact Module.Free.of_basis
    (basisOfNestedKernelAndQuotient C₀ C₁ Ideal.le_radical bPrincipal bCut v hv hGeneric hClear)

omit [Finite ι] [Finite κ] [Nontrivial ι] in
/-- The ideal of the later prefix inside the earlier quotient is projective
when both prefix quotients are free over the vertical coefficients. -/
theorem middlePrefix_kernel_projective
    (hEarlier : Module.Free V Q) (hLater : Module.Free V (A ⧸ J)) :
    Module.Projective V ↥(prefixKernel) := by
  let : CommRing Q := Ideal.Quotient.commRing I
  let : (Ideal.map q J).IsTwoSided :=
    ⟨fun y hx ↦ mul_comm y _ ▸ (Ideal.map q J).mul_mem_left y hx⟩
  let W : Submodule V Q := prefixKernel
  have hIJ : I ≤ J := by
    rw [earlierPrefix_arrangementIdeal_eq_inf]
    exact inf_le_left
  let e : (Q ⧸ W) ≃ₗ[V] (A ⧸ J) :=
    (DoubleQuot.quotQuotEquivQuotOfLEₐ V hIJ).toLinearEquiv
  let : Module.Free V (Q ⧸ W) := Module.Free.of_equiv' hLater e.symm
  let : Module.Free V Q := hEarlier
  obtain ⟨s, hs⟩ := Module.projective_lifting_property W.mkQ (LinearMap.id (R := V))
    W.mkQ_surjective
  have hSection (x : Q ⧸ W) : W.mkQ (s x) = x := DFunLike.congr_fun hs x
  let p : Q →ₗ[V] Q := LinearMap.id - s.comp W.mkQ
  have hp (x : Q) : p x ∈ W := by
    change x - s (W.mkQ x) ∈ W
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hSection, sub_self]
  refine Module.Projective.of_split W.subtype (p.codRestrict W hp) ?_
  ext x
  change x.val - s (W.mkQ x.val) = x.val
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr x.property, map_zero, sub_zero]

end QtSelection.Geometry.Polygraph
