import QtSelection.LR.Horn.Spectra.GeometricHornSingletonConverse
import QtSelection.LR.Horn.Spectra.SchubertCoordinateSubspace
import QtSelection.LR.Horn.Spectra.SchubertFlagDuality
import QtSelection.LR.Horn.Spectra.SchubertFrameGlobalization
import QtSelection.LR.Horn.Spectra.SchubertOrderedSplit
import QtSelection.LR.Pieri

/-!
# Orthogonal duality for geometric Horn tests

For invertible coordinate frames the incidence conditions are precisely
those of complete flags. Orthogonal complement replaces each list of
positions by the reflected complement. The inverse-frame result
extends from invertible frames to arbitrary linear maps.
-/

noncomputable section

open scoped InnerProductSpace

namespace QtSelection.LR.Horn

private abbrev Plane (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Coordinates (n : ℕ) := Fin n → ℂ

private def readBasis {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ (Plane n)) :
    Plane n ≃ₗ[ℂ] Coordinates n :=
  b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)

private def readFlag {n : ℕ} (T : Plane n →ₗ[ℂ] Coordinates n) (a : ℕ) :
    Submodule ℂ (Plane n) :=
  (flagCoordinateSubspace (spectralPrefix n a)).comap T

private theorem monotone_readFlag {n : ℕ} (T : Plane n →ₗ[ℂ] Coordinates n) :
    Monotone (readFlag T) := by
  intro a b hab
  apply Submodule.comap_mono (flagCoordinateSubspace_mono ?_)
  intro i hi
  exact (mem_spectralPrefix i).mpr (((mem_spectralPrefix i).mp hi).trans_le hab)

private theorem comap_readBasis_eq_span {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ (Plane n))
    (s : Finset (Fin n)) :
    (flagCoordinateSubspace s).comap (readBasis b).toLinearMap =
      Submodule.span ℂ (b '' (s : Set (Fin n))) := by
  ext v
  let e := b.toBasis
  change ((readBasis b) v ∈ flagCoordinateSubspace s) ↔
    v ∈ Submodule.span ℂ (e '' (s : Set (Fin n)))
  rw [mem_flagCoordinateSubspace, e.mem_span_image]
  change (∀ j ∉ s, e.repr v j = 0) ↔ (↑(e.repr v).support : Set (Fin n)) ⊆ ↑s
  exact ⟨fun h j hj ↦ by_contra fun h' ↦ (Finsupp.mem_support_iff.mp hj) (h j h'),
    fun h j hj ↦ Finsupp.notMem_support_iff.mp (fun h' ↦ hj (h h'))⟩

private theorem finrank_readFlag {n : ℕ} (T : Plane n ≃ₗ[ℂ] Coordinates n)
    (a : ℕ) (ha : a ≤ n) : Module.finrank ℂ (readFlag T.toLinearMap a) = a := by
  change Module.finrank ℂ ((flagCoordinateSubspace (spectralPrefix n a)).comap T.toLinearMap) = a
  rw [finrank_comap_of_linearEquiv, finrank_flagCoordinateSubspace, card_spectralPrefix ha]

private theorem exists_readFlag_of_complete {n : ℕ} (F : ℕ → Submodule ℂ (Plane n))
    (hF : Monotone F) (hDim : ∀ a ≤ n, Module.finrank ℂ (F a) = a) :
    ∃ T : Plane n ≃ₗ[ℂ] Coordinates n, ∀ a ≤ n, readFlag T.toLinearMap a = F a := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_mem_subspaces finrank_euclideanSpace_fin
    (fun i : Fin n ↦ F (i.val + 1))
    (fun i ↦ (hDim _ (Nat.succ_le_of_lt i.isLt)).ge)
  refine ⟨readBasis b, fun a ha ↦ ?_⟩
  apply Submodule.eq_of_le_of_finrank_le _ ((hDim a ha).trans (finrank_readFlag (readBasis b) a ha).symm).le
  change (flagCoordinateSubspace (spectralPrefix n a)).comap (readBasis b).toLinearMap ≤ F a
  rw [comap_readBasis_eq_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact hF (Nat.succ_le_of_lt ((mem_spectralPrefix i).mp hi)) (hb i)

private def revRead (n : ℕ) : Coordinates n ≃ₗ[ℂ] Coordinates n :=
  LinearEquiv.piCongrLeft' ℂ (fun _ : Fin n ↦ ℂ) Fin.revPerm

@[simp] private theorem revRead_apply {n : ℕ} (v : Coordinates n) (i : Fin n) :
    revRead n v i = v i.rev := rfl

private theorem comap_tail_revRead {n : ℕ} (k : Fin n) (T : Plane n →ₗ[ℂ] Coordinates n) :
    (flagCoordinateSubspace (Finset.Ici k)).comap ((revRead n).toLinearMap.comp T) =
      readFlag T (k.rev.val + 1) := by
  ext v
  change (revRead n (T v) ∈ flagCoordinateSubspace (Finset.Ici k)) ↔
    (T v ∈ flagCoordinateSubspace (spectralPrefix n (k.rev.val + 1)))
  simp only [mem_flagCoordinateSubspace, revRead_apply, Finset.mem_Ici, mem_spectralPrefix]
  constructor
  · intro h i hi
    have hir : i.rev < k := by
      apply Fin.rev_lt_iff.mpr
      change k.rev.val < i.val
      omega
    simpa only [Fin.rev_rev] using h i.rev hir.not_ge
  · intro h i hi
    have hir : k.rev < i.rev := Fin.rev_lt_rev.mpr (lt_of_not_ge hi)
    exact h i.rev (by omega)

private theorem comap_head {n : ℕ} (k : Fin n) (T : Plane n →ₗ[ℂ] Coordinates n) :
    (flagCoordinateSubspace (Finset.Iic k)).comap T = readFlag T (k.val + 1) := by
  have h : Finset.Iic k = spectralPrefix n (k.val + 1) := by
    ext i
    rw [Finset.mem_Iic, mem_spectralPrefix]
    exact Nat.lt_succ_iff.symm
  rw [h]
  rfl

private theorem head_incidence_iff {p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (hOrd : StrictMono (fun i ↦ e (.inl i))) (T : Plane n →ₗ[ℂ] Coordinates n)
    (W : Submodule ℂ (Plane n)) :
    (∀ i : Fin p, i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓
      (flagCoordinateSubspace (Finset.Iic (e (.inl i)))).comap T)) ↔
      FlagIncidence W (readFlag T) (selectedSpectralSlots e) := by
  let S := selectedSpectralSlots e
  have hCard : S.card = p := card_selectedSpectralSlots e
  have hEmb : (fun i : Fin p ↦ e (.inl i)) = S.orderEmbOfFin hCard :=
    Finset.orderEmbOfFin_unique _ (fun i ↦ (mem_selectedSpectralSlots e _).mpr ⟨i, rfl⟩) hOrd
  have hPos (i : Fin S.card) : position S i = e (.inl (Fin.cast hCard i)) := by
    have h := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
      (h := rfl) (h' := hCard) (i := i) (j := Fin.cast hCard i)).mpr rfl
    exact h.trans (congrFun hEmb _).symm
  rw [flagIncidence_iff_position W (readFlag T) (monotone_readFlag T) S]
  constructor
  · intro h i
    rw [hPos, ← comap_head]
    exact h (Fin.cast hCard i)
  · intro h i
    have hi := h (Fin.cast hCard.symm i)
    rw [hPos, Fin.cast_cast, Fin.cast_eq_self, ← comap_head] at hi
    exact hi

private theorem tail_incidence_iff {p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (hOrd : StrictMono (fun i ↦ e (.inl i))) (T : Plane n →ₗ[ℂ] Coordinates n)
    (W : Submodule ℂ (Plane n)) :
    (∀ i : Fin p, p - i.val ≤ Module.finrank ℂ ↥(W ⊓
      (flagCoordinateSubspace (Finset.Ici (e (.inl i)))).comap ((revRead n).toLinearMap.comp T))) ↔
      FlagIncidence W (readFlag T) ((selectedSpectralSlots e).map Fin.revPerm.toEmbedding) := by
  let S := (selectedSpectralSlots e).map Fin.revPerm.toEmbedding
  have hCard : S.card = p := (Finset.card_map _).trans (card_selectedSpectralSlots e)
  have hEmb : (fun i : Fin p ↦ (e (.inl i.rev)).rev) = S.orderEmbOfFin hCard :=
    Finset.orderEmbOfFin_unique _
      (fun i ↦ Finset.mem_map.mpr ⟨e (.inl i.rev), (mem_selectedSpectralSlots e _).mpr ⟨i.rev, rfl⟩, rfl⟩)
      (fun i j hij ↦ Fin.rev_lt_rev.mpr (hOrd (Fin.rev_lt_rev.mpr hij)))
  have hPos (i : Fin S.card) : position S i = (e (.inl (Fin.cast hCard i).rev)).rev := by
    have h := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
      (h := rfl) (h' := hCard) (i := i) (j := Fin.cast hCard i)).mpr rfl
    exact h.trans (congrFun hEmb _).symm
  have hCount (i : Fin p) : p - i.rev.val = i.val + 1 := by
    rw [Fin.val_rev]
    have hi := i.isLt
    omega
  rw [flagIncidence_iff_position W (readFlag T) (monotone_readFlag T) S]
  constructor
  · intro h i
    rw [hPos, ← comap_tail_revRead]
    simpa only [hCount, Fin.val_cast] using h (Fin.cast hCard i).rev
  · intro h i
    have hi := h (Fin.cast hCard.symm i.rev)
    have hc : Fin.cast hCard (Fin.cast hCard.symm i.rev) = i.rev := Fin.ext rfl
    rw [hPos, hc, Fin.rev_rev, ← comap_tail_revRead] at hi
    have hIndex : (Fin.cast hCard.symm i.rev).val + 1 = p - i.val := by
      simpa only [Fin.val_cast, Fin.rev_rev] using (hCount i.rev).symm
    rwa [hIndex] at hi

/-- Read the two input flags in reverse order and the output flag in increasing order. -/
def completeFlagHornPositions {n : ℕ} (I J K : Finset (Fin n)) : Fin 3 → Finset (Fin n) :=
  ![I.map Fin.revPerm.toEmbedding, J.map Fin.revPerm.toEmbedding, K]

/-- Every triple of complete flags has a common incident plane at the chosen Horn positions. -/
def CompleteFlagHornTest {n : ℕ} (I J K : Finset (Fin n)) : Prop :=
  ∀ F : Fin 3 → ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin n)), (∀ j, Monotone (F j)) →
    (∀ j a, a ≤ n → Module.finrank ℂ (F j a) = a) →
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ W = K.card ∧
      ∀ j, FlagIncidence W (F j) (completeFlagHornPositions I J K j)

private def euclideanCoordinates (n : ℕ) : Plane n ≃ₗ[ℂ] Coordinates n :=
  WithLp.linearEquiv 2 ℂ _

private theorem finrank_inf_comap_euclideanCoordinates {n : ℕ}
    (W : Submodule ℂ (Coordinates n)) (T : Plane n →ₗ[ℂ] Coordinates n) (s : Finset (Fin n)) :
    Module.finrank ℂ ↥(W.comap (euclideanCoordinates n).toLinearMap ⊓
        (flagCoordinateSubspace s).comap T) =
      Module.finrank ℂ ↥(W ⊓
        (flagCoordinateSubspace s).comap (T.comp (euclideanCoordinates n).symm.toLinearMap)) := by
  let u := euclideanCoordinates n
  have he : W.comap u.toLinearMap ⊓ (flagCoordinateSubspace s).comap T =
      (W ⊓ (flagCoordinateSubspace s).comap (T.comp u.symm.toLinearMap)).comap u.toLinearMap := by
    ext v
    change u v ∈ W ∧ T v ∈ flagCoordinateSubspace s ↔
      u v ∈ W ∧ T (u.symm (u v)) ∈ flagCoordinateSubspace s
    rw [u.symm_apply_apply]
  rw [he, finrank_comap_of_linearEquiv]

/-- A geometric Horn test has a common incident plane for every triple of complete flags. -/
theorem GeometricHornIndices.completeFlagHornTest {n : ℕ} {I J K : Finset (Fin n)}
    (h : GeometricHornIndices I J K) : CompleteFlagHornTest I J K := by
  obtain ⟨p, q, eA, eB, eC, _, _, hA, hB, hC, rfl, rfl, rfl, hAll⟩ := h
  intro F hF hDim
  choose e hE using fun j ↦ exists_readFlag_of_complete (F j) (hF j) (hDim j)
  let u := euclideanCoordinates n
  let a : Plane n →ₗ[ℂ] Coordinates n := (revRead n).toLinearMap.comp (e 0).toLinearMap
  let b : Plane n →ₗ[ℂ] Coordinates n := (revRead n).toLinearMap.comp (e 1).toLinearMap
  let c : Plane n →ₗ[ℂ] Coordinates n := (e 2).toLinearMap
  obtain ⟨V, hV, hFlags⟩ := hAll ![a.comp u.symm.toLinearMap, b.comp u.symm.toLinearMap,
    c.comp u.symm.toLinearMap]
  let W := V.comap u.toLinearMap
  refine ⟨W, (finrank_comap_of_linearEquiv u V).trans (hV.trans (card_selectedSpectralSlots eC).symm), ?_⟩
  have hReadA : FlagIncidence W (readFlag (e 0).toLinearMap)
      ((selectedSpectralSlots eA).map Fin.revPerm.toEmbedding) := by
    apply (tail_incidence_iff eA hA _ W).mp
    intro i
    change p - i.val ≤ Module.finrank ℂ ↥(W ⊓
      (flagCoordinateSubspace (Finset.Ici (eA (.inl i)))).comap a)
    rw [finrank_inf_comap_euclideanCoordinates]
    exact hFlags 0 i
  have hReadB : FlagIncidence W (readFlag (e 1).toLinearMap)
      ((selectedSpectralSlots eB).map Fin.revPerm.toEmbedding) := by
    apply (tail_incidence_iff eB hB _ W).mp
    intro i
    change p - i.val ≤ Module.finrank ℂ ↥(W ⊓
      (flagCoordinateSubspace (Finset.Ici (eB (.inl i)))).comap b)
    rw [finrank_inf_comap_euclideanCoordinates]
    exact hFlags 1 i
  have hReadC : FlagIncidence W (readFlag (e 2).toLinearMap) (selectedSpectralSlots eC) := by
    apply (head_incidence_iff eC hC _ W).mp
    intro i
    change i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓
      (flagCoordinateSubspace (Finset.Iic (eC (.inl i)))).comap c)
    rw [finrank_inf_comap_euclideanCoordinates]
    exact hFlags 2 i
  intro j t ht
  rw [← hE j t ht]
  fin_cases j
  · exact hReadA t ht
  · exact hReadB t ht
  · exact hReadC t ht

private theorem geometric_of_completeFlagTest {n : ℕ} {I J K : Finset (Fin n)}
    (hI : I.card = K.card) (hJ : J.card = K.card) (hK₀ : 0 < K.card) (hKn : K.card < n)
    (h : CompleteFlagHornTest I J K) : GeometricHornIndices I J K := by
  let p := K.card
  let q := n - p
  let eA := orderedSplit I p q hI (by rw [Finset.card_compl, Fintype.card_fin, hI])
  let eB := orderedSplit J p q hJ (by rw [Finset.card_compl, Fintype.card_fin, hJ])
  let eC := orderedSplit K p q rfl (by rw [Finset.card_compl, Fintype.card_fin])
  have hA : StrictMono (fun i ↦ eA (.inl i)) := strictMono_orderedSplit_inl _ _ _
  have hB : StrictMono (fun i ↦ eB (.inl i)) := strictMono_orderedSplit_inl _ _ _
  have hC : StrictMono (fun i ↦ eC (.inl i)) := strictMono_orderedSplit_inl _ _ _
  have hIA : selectedSpectralSlots eA = I := selectedSpectralSlots_orderedSplit _ _ _
  have hJB : selectedSpectralSlots eB = J := selectedSpectralSlots_orderedSplit _ _ _
  have hKC : selectedSpectralSlots eC = K := selectedSpectralSlots_orderedSplit _ _ _
  refine ⟨p, q, eA, eB, eC, hK₀, Nat.sub_pos_of_lt hKn, hA, hB, hC,
    hIA.symm, hJB.symm, hKC.symm, ?_⟩
  apply coordinateFlagIncidence_of_all_linearEquiv
  intro e
  let u := euclideanCoordinates n
  let t : Fin 3 → Plane n ≃ₗ[ℂ] Coordinates n :=
    ![((u.trans (e 0)).trans (revRead n)), ((u.trans (e 1)).trans (revRead n)), u.trans (e 2)]
  obtain ⟨W, hW, hInc⟩ := h (fun f ↦ readFlag (t f).toLinearMap)
    (fun f ↦ monotone_readFlag _) (fun f ↦ finrank_readFlag (t f))
  let V := W.map u.toLinearMap
  have hVW : V.comap u.toLinearMap = W := Submodule.comap_map_eq_of_injective u.injective _
  have hRead (f : Fin 3) :
      ((e f).toLinearMap.comp u.toLinearMap).comp u.symm.toLinearMap = (e f).toLinearMap := by
    apply LinearMap.ext
    intro v
    change e f (u (u.symm v)) = e f v
    rw [u.apply_symm_apply]
  have hDim (f : Fin 3) (s : Finset (Fin n)) :
      Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace s).comap ((e f).toLinearMap.comp u.toLinearMap)) =
        Module.finrank ℂ ↥(V ⊓ (flagCoordinateSubspace s).comap (e f).toLinearMap) := by
    rw [← hVW, finrank_inf_comap_euclideanCoordinates, hRead]
  have hTwice (f : Fin 3) :
      (revRead n).toLinearMap.comp ((u.trans (e f)).trans (revRead n)).toLinearMap =
        (e f).toLinearMap.comp u.toLinearMap := by
    apply LinearMap.ext
    intro v
    funext i
    change revRead n (revRead n (e f (u v))) i = e f (u v) i
    rw [revRead_apply, revRead_apply, Fin.rev_rev]
  have hIncA := hInc 0
  change FlagIncidence W (readFlag (t 0).toLinearMap) (I.map Fin.revPerm.toEmbedding) at hIncA
  rw [← hIA] at hIncA
  have hIncA' := (tail_incidence_iff eA hA _ W).mpr hIncA
  have hIncB := hInc 1
  change FlagIncidence W (readFlag (t 1).toLinearMap) (J.map Fin.revPerm.toEmbedding) at hIncB
  rw [← hJB] at hIncB
  have hIncB' := (tail_incidence_iff eB hB _ W).mpr hIncB
  have hIncC := hInc 2
  change FlagIncidence W (readFlag (t 2).toLinearMap) K at hIncC
  rw [← hKC] at hIncC
  have hIncC' := (head_incidence_iff eC hC _ W).mpr hIncC
  refine ⟨V, (LinearEquiv.finrank_map_eq u W).trans hW, fun f i ↦ ?_⟩
  fin_cases f
  · have he := hIncA' i
    change p - i.val ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace
      (Finset.Ici (eA (.inl i)))).comap ((revRead n).toLinearMap.comp
        ((u.trans (e 0)).trans (revRead n)).toLinearMap)) at he
    rw [hTwice 0, hDim 0] at he
    exact he
  · have he := hIncB' i
    change p - i.val ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace
      (Finset.Ici (eB (.inl i)))).comap ((revRead n).toLinearMap.comp
        ((u.trans (e 1)).trans (revRead n)).toLinearMap)) at he
    rw [hTwice 1, hDim 1] at he
    exact he
  · have he := hIncC' i
    change i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓
      (flagCoordinateSubspace (Finset.Iic (eC (.inl i)))).comap
        ((e 2).toLinearMap.comp u.toLinearMap)) at he
    rw [hDim 2] at he
    exact he

private theorem mem_map_rev_iff {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    i ∈ S.map Fin.revPerm.toEmbedding ↔ i.rev ∈ S := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.rev_rev] using hj
  · exact fun hi ↦ ⟨i.rev, hi, Fin.rev_rev i⟩

theorem reflectedComplement_map_rev {n : ℕ} (S : Finset (Fin n)) :
    reflectedComplement (S.map Fin.revPerm.toEmbedding) =
      (reflectedComplement S).map Fin.revPerm.toEmbedding := by
  ext i
  simp only [reflectedComplement, mem_map_rev_iff, Finset.mem_compl, Fin.rev_rev]

private theorem reflectedComplement_completeFlagHornPositions {n : ℕ} (I J K : Finset (Fin n))
    (j : Fin 3) :
    reflectedComplement (completeFlagHornPositions I J K j) =
      completeFlagHornPositions (reflectedComplement I) (reflectedComplement J) (reflectedComplement K) j := by
  fin_cases j
  · exact reflectedComplement_map_rev I
  · exact reflectedComplement_map_rev J
  · rfl

private theorem geometric_card_inputs {n : ℕ} {I J K : Finset (Fin n)}
    (h : GeometricHornIndices I J K) : I.card = K.card ∧ J.card = K.card := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, _⟩ := h
  simp only [card_selectedSpectralSlots, and_self]

/-- For proper equal-size index sets, testing arbitrary coordinate frames
is equivalent to testing all triples of complete flags. -/
theorem geometricHornIndices_iff_completeFlagHornTest {n : ℕ} {I J K : Finset (Fin n)}
    (hI : I.card = K.card) (hJ : J.card = K.card) (hK₀ : 0 < K.card) (hKn : K.card < n) :
    GeometricHornIndices I J K ↔ CompleteFlagHornTest I J K :=
  ⟨GeometricHornIndices.completeFlagHornTest, geometric_of_completeFlagTest hI hJ hK₀ hKn⟩

/-- Reflected complementation preserves universal Schubert incidence for Horn tests. -/
theorem GeometricHornIndices.reflectedComplement {n : ℕ} {I J K : Finset (Fin n)}
    (h : GeometricHornIndices I J K) :
    GeometricHornIndices (reflectedComplement I) (reflectedComplement J) (reflectedComplement K) := by
  obtain ⟨hI, hJ⟩ := geometric_card_inputs h
  obtain ⟨hK₀, hKn⟩ := h.card_output
  have hPositive : 0 < (Horn.reflectedComplement K).card := by
    rw [card_reflectedComplement]
    exact Nat.sub_pos_of_lt hKn
  have hProper : (Horn.reflectedComplement K).card < n := by
    rw [card_reflectedComplement]
    exact Nat.sub_lt (hK₀.trans hKn) hK₀
  apply geometric_of_completeFlagTest
    (by simp [hI]) (by simp [hJ]) hPositive hProper
  intro F hF hDim
  let G (j : Fin 3) (a : ℕ) := (F j (n - a))ᗮ
  have hG (j : Fin 3) : Monotone (G j) := by
    intro a b hab
    exact Submodule.orthogonal_le (hF j (Nat.sub_le_sub_left hab n))
  have hDimG (j : Fin 3) (a : ℕ) (ha : a ≤ n) : Module.finrank ℂ (G j a) = a := by
    have hRank := (F j (n - a)).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hDim j _ (Nat.sub_le _ _)] at hRank
    change n - a + Module.finrank ℂ (G j a) = n at hRank
    omega
  obtain ⟨W, hW, hInc⟩ := h.completeFlagHornTest G hG hDimG
  have hOrth : Module.finrank ℂ Wᗮ = (Horn.reflectedComplement K).card := by
    have hRank := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hW] at hRank
    rw [card_reflectedComplement]
    omega
  refine ⟨Wᗮ, hOrth, fun j a ha ↦ ?_⟩
  have hCard : Module.finrank ℂ W = (completeFlagHornPositions I J K j).card := by
    rw [hW]
    fin_cases j
    · change K.card = (I.map Fin.revPerm.toEmbedding).card
      rw [Finset.card_map, hI]
    · change K.card = (J.map Fin.revPerm.toEmbedding).card
      rw [Finset.card_map, hJ]
    · rfl
  have hDual := (flagIncidence_orthogonal_iff W (G j) (completeFlagHornPositions I J K j)
    finrank_euclideanSpace_fin hCard (hDimG j)).mpr (hInc j)
  have hStep := hDual a ha
  have hFlag : (G j (n - a))ᗮ = F j a := by
    change ((F j (n - (n - a)))ᗮ)ᗮ = F j a
    rw [Nat.sub_sub_self ha, Submodule.orthogonal_orthogonal]
  change _ ≤ Module.finrank ℂ ↥(Wᗮ ⊓ (G j (n - a))ᗮ) at hStep
  rwa [reflectedComplement_completeFlagHornPositions, hFlag] at hStep

private theorem reflectedComplement_reflectedComplement {n : ℕ} (S : Finset (Fin n)) :
    reflectedComplement (reflectedComplement S) = S := by
  ext i
  simp only [reflectedComplement, mem_map_rev_iff, Finset.mem_compl, Fin.rev_rev, not_not]

/-- Orthogonal duality identifies the geometric Horn tests for complementary ranks. -/
theorem geometricHornIndices_reflectedComplement_iff {n : ℕ} (I J K : Finset (Fin n)) :
    GeometricHornIndices (reflectedComplement I) (reflectedComplement J) (reflectedComplement K) ↔
      GeometricHornIndices I J K := by
  constructor
  · intro h
    simpa only [reflectedComplement_reflectedComplement] using h.reflectedComplement
  · exact GeometricHornIndices.reflectedComplement

private theorem reflectedComplement_compl_singleton {n : ℕ} (i : Fin n) :
    reflectedComplement (({i} : Finset (Fin n))ᶜ) = {i.rev} := by
  simp [reflectedComplement]

/-- A codimension-one geometric Horn test is exactly the lower Weyl index bound. -/
theorem geometricHornIndices_compl_singletons_iff {n : ℕ} (hn : 1 < n) (i j k : Fin n) :
    GeometricHornIndices ({i}ᶜ) ({j}ᶜ) ({k}ᶜ) ↔ n - 1 + k.val ≤ i.val + j.val := by
  rw [← geometricHornIndices_reflectedComplement_iff, reflectedComplement_compl_singleton,
    reflectedComplement_compl_singleton, reflectedComplement_compl_singleton,
    geometricHornIndices_singleton_iff hn]
  simp only [Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  omega

private theorem pi_compl_singleton_eq_column {n : ℕ} (i : Fin n) :
    pi ({i}ᶜ) = (rowShape i.rev.val).transpose := by
  rw [pi_compl_eq_transpose_tau]
  congr 1
  apply YoungDiagram.rowLen_injective
  funext a
  rw [rowLen_tau_singleton, rowShape_rowLen, Fin.val_rev]
  split_ifs <;> omega

private theorem card_pi_compl_singleton_eq_rev {n : ℕ} (i : Fin n) :
    (pi ({i}ᶜ)).card = i.rev.val := by
  rw [pi_compl_singleton_eq_column, YoungDiagram.card_transpose, rowShape_card]

/-- On the degree-equality slice, each codimension-one test has LR coefficient one. -/
theorem coefficient_compl_singletons_eq_one_of_degree {n : ℕ} (i j k : Fin n)
    (hDegree : (pi ({k}ᶜ)).card = (pi ({i}ᶜ)).card + (pi ({j}ᶜ)).card) :
    coefficient (pi ({i}ᶜ)) (pi ({j}ᶜ)) (pi ({k}ᶜ)) = 1 := by
  simp only [card_pi_compl_singleton_eq_rev] at hDegree
  rw [pi_compl_singleton_eq_column, pi_compl_singleton_eq_column, pi_compl_singleton_eq_column,
    coefficient_transpose]
  apply (coefficient_rowShape_eq_one_iff _ _ _).mpr
  refine ⟨⟨?_, ?_⟩, by simpa using hDegree⟩
  · intro p hp
    rw [YoungDiagram.mem_iff_lt_rowLen, rowShape_rowLen] at hp ⊢
    split_ifs at hp ⊢ <;> omega
  · intro a
    rw [rowShape_colLen, rowShape_colLen]
    split_ifs <;> omega

/-- The geometric and positive LR tests agree in codimension one at equal degree. -/
theorem geometricHornIndices_compl_singletons_iff_coefficient_pos {n : ℕ}
    (hn : 1 < n) (i j k : Fin n)
    (hDegree : (pi ({k}ᶜ)).card = (pi ({i}ᶜ)).card + (pi ({j}ᶜ)).card) :
    GeometricHornIndices ({i}ᶜ) ({j}ᶜ) ({k}ᶜ) ↔
      0 < coefficient (pi ({i}ᶜ)) (pi ({j}ᶜ)) (pi ({k}ᶜ)) := by
  rw [geometricHornIndices_compl_singletons_iff hn, coefficient_compl_singletons_eq_one_of_degree i j k hDegree]
  simp only [card_pi_compl_singleton_eq_rev, Fin.val_rev] at hDegree
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  omega

end QtSelection.LR.Horn
