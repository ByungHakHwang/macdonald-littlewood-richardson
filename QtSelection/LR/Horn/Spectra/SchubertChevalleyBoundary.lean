import QtSelection.LR.Horn.Spectra.SchubertIntersectionDuality
import PartitionDivision.TauCeti.Combinatorics.Young.Corner

/-!
# The boundary cut out by the pivot complement

On a weak Schubert locus the condition of meeting the complement of its
coordinate pivot space cuts out its boundary. The boundary is the union
of the weak loci whose dimensions are one below the starting dimension.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- A plane in the weak Schubert locus of the standard increasing flag. -/
def CoordinateHeadSchubertIncidence (S : Finset (Fin n)) (W : Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∀ k ≤ n, (S ∩ spectralPrefix n k).card ≤ Module.finrank ℂ ↥(W ⊓ coordinateHead n k)

private theorem card_coordinatePosition (W : Submodule ℂ (Fin n → ℂ)) :
    (flagPosition (n := n) W (coordinateHead n)).card = Module.finrank ℂ W :=
  card_flagPosition W (coordinateHead n) (Module.finrank_fin_fun ℂ)
    (monotone_coordinateHead n) finrank_coordinateHead

private theorem prefix_card_le_of_pi_le {S T : Finset (Fin n)} (hS : S.card = p) (hT : T.card = p)
    (h : pi T ≤ pi S) (k : ℕ) : (S ∩ spectralPrefix n k).card ≤ (T ∩ spectralPrefix n k).card := by
  rw [← image_orderEmbOfFin_univ S hS, ← image_orderEmbOfFin_univ T hT,
    card_prefix_image _ (S.orderEmbOfFin hS).injective, card_prefix_image _ (T.orderEmbOfFin hT).injective]
  apply Finset.card_le_card
  intro i hi
  apply Finset.mem_filter.mpr
  have hPos : ((T.orderEmbOfFin hT) i).val ≤ ((S.orderEmbOfFin hS) i).val := slots_le_of_pi_le T S hT hS h i
  exact ⟨Finset.mem_univ _, hPos.trans_lt (Finset.mem_filter.mp hi).2⟩

theorem coordinateHeadSchubertIncidence_iff_pi_le (S : Finset (Fin n))
    (W : Submodule ℂ (Fin n → ℂ)) (hCard : S.card = Module.finrank ℂ W) :
    CoordinateHeadSchubertIncidence S W ↔ pi (flagPosition (n := n) W (coordinateHead n)) ≤ pi S := by
  let T := flagPosition (n := n) W (coordinateHead n)
  have hT : T.card = Module.finrank ℂ W := card_coordinatePosition W
  have hRank (k : ℕ) (hk : k ≤ n) : Module.finrank ℂ ↥(W ⊓ coordinateHead n k) =
      (T ∩ spectralPrefix n k).card :=
    finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead k hk
  constructor
  · intro h
    apply pi_le_of_prefix_card_le (hT.trans hCard.symm)
    intro k hk
    exact (h k hk).trans (hRank k hk).le
  · intro h k hk
    rw [hRank k hk]
    exact prefix_card_le_of_pi_le hCard hT h k

/-- In the weak locus, meeting the pivot complement is equivalent to being
in a smaller position stratum. -/
theorem coordinateHeadSchubertIncidence_meets_compl_iff (S : Finset (Fin n))
    (W : Submodule ℂ (Fin n → ℂ)) (hCard : S.card = Module.finrank ℂ W)
    (hWeak : CoordinateHeadSchubertIncidence S W) :
    W ⊓ flagCoordinateSubspace Sᶜ ≠ ⊥ ↔ flagPosition (n := n) W (coordinateHead n) ≠ S := by
  constructor
  · intro hMeet hEqual
    apply hMeet
    apply eq_bot_iff.mpr
    intro x hx
    have hInj := injective_pivotRestriction_of_flagPosition W S hEqual
    have hRes : pivotRestriction W S ⟨x, hx.1⟩ = pivotRestriction W S 0 := by
      rw [map_zero]
      funext j
      exact (mem_flagCoordinateSubspace _ _).mp hx.2 j (by simp [j.property])
    rw [Submodule.mem_bot]
    exact congrArg Subtype.val (hInj hRes)
  · intro hStrict hDisjoint
    let T := flagPosition (n := n) W (coordinateHead n)
    have hT : T.card = S.card := (card_coordinatePosition W).trans hCard.symm
    have hPi := (coordinateHeadSchubertIncidence_iff_pi_le S W hCard).mp hWeak
    obtain ⟨k, hk, hSmall⟩ : ∃ k ≤ n, (S ∩ spectralPrefix n k).card < (T ∩ spectralPrefix n k).card := by
      by_contra! h
      have hRev := pi_le_of_prefix_card_le hT.symm h
      exact hStrict (eq_of_pi_eq_of_card_eq (le_antisymm hPi hRev) hT)
    let V := W ⊓ coordinateHead n k
    let H := S ∩ spectralPrefix n k
    let L := pivotRestriction V H
    have hInj : Function.Injective L := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro x hx
      have hZero := LinearMap.mem_ker.mp hx
      have hMem : x.val ∈ flagCoordinateSubspace Sᶜ := by
        apply (mem_flagCoordinateSubspace _ _).mpr
        intro j hj
        have hJ : j ∈ S := by simpa using hj
        by_cases hK : j ∈ spectralPrefix n k
        · exact congrFun hZero ⟨j, Finset.mem_inter.mpr ⟨hJ, hK⟩⟩
        · exact (mem_flagCoordinateSubspace _ _).mp x.property.2 j hK
      have hxW : x.val ∈ W ⊓ flagCoordinateSubspace Sᶜ := ⟨x.property.1, hMem⟩
      rw [hDisjoint, Submodule.mem_bot] at hxW
      rw [Submodule.mem_bot]
      exact Subtype.ext hxW
    have hBound := LinearMap.finrank_le_finrank_of_injective hInj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hBound
    change Module.finrank ℂ ↥(W ⊓ coordinateHead n k) ≤ (S ∩ spectralPrefix n k).card at hBound
    rw [finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead k hk] at hBound
    exact (not_lt_of_ge hBound) hSmall

private theorem exists_corner_erasure_between {D X : YoungDiagram} (h : X < D) :
    ∃ T : YoungDiagram, X ≤ T ∧ T ≤ D ∧ T.card+1 = D.card := by
  classical
  let A := D.cells \ X.cells
  have hA : A.Nonempty := Finset.sdiff_nonempty.mpr
    (fun he ↦ h.not_ge (YoungDiagram.cells_subset_iff.mp he))
  obtain ⟨c, hc, hm⟩ := Finset.exists_max_image A (fun i ↦ i.1+i.2) hA
  have hc' := Finset.mem_sdiff.mp hc
  have hCorner : YoungDiagram.IsCorner D c := by
    refine ⟨hc'.1, ?_, ?_⟩
    · intro hRight
      have hi : (c.1, c.2+1) ∉ X := fun hh ↦ hc'.2 (X.up_left_mem le_rfl (Nat.le_succ _) hh)
      have hMax := hm (c.1, c.2+1) (Finset.mem_sdiff.mpr ⟨hRight, hi⟩)
      dsimp at hMax
      omega
    · intro hBelow
      have hi : (c.1+1, c.2) ∉ X := fun hh ↦ hc'.2 (X.up_left_mem (Nat.le_succ _) le_rfl hh)
      have hMax := hm (c.1+1, c.2) (Finset.mem_sdiff.mpr ⟨hBelow, hi⟩)
      dsimp at hMax
      omega
  refine ⟨D.erase c, ?_, YoungDiagram.erase_le _ _, hCorner.card_erase⟩
  intro t ht
  exact hCorner.mem_erase_iff.mpr ⟨h.le ht, fun he ↦ hc'.2 (he ▸ ht)⟩

/-- Cutting the weak Schubert locus by the pivot complement leaves the
union of its codimension-one Schubert loci. -/
theorem coordinateHeadSchubertIncidence_meets_compl_iff_exists_cover (S : Finset (Fin n))
    (W : Submodule ℂ (Fin n → ℂ)) (hS : S.card = p) (hW : Module.finrank ℂ W = p)
    (hWeak : CoordinateHeadSchubertIncidence S W) :
    W ⊓ flagCoordinateSubspace Sᶜ ≠ ⊥ ↔ ∃ U : Finset (Fin n),
      U.card = p ∧ pi U ≤ pi S ∧ (pi U).card+1 = (pi S).card ∧ CoordinateHeadSchubertIncidence U W := by
  let T := flagPosition (n := n) W (coordinateHead n)
  have hCard : S.card = Module.finrank ℂ W := hS.trans hW.symm
  rw [coordinateHeadSchubertIncidence_meets_compl_iff S W hCard hWeak]
  have hLe := (coordinateHeadSchubertIncidence_iff_pi_le S W hCard).mp hWeak
  constructor
  · intro hNe
    have hT : T.card = S.card := (card_coordinatePosition W).trans hCard.symm
    have hLt : pi T < pi S := lt_of_le_of_ne hLe (fun he ↦ hNe (eq_of_pi_eq_of_card_eq he hT))
    obtain ⟨D, hTD, hDS, hD⟩ := exists_corner_erasure_between hLt
    have hHeight : D.colLen 0 ≤ p := by
      apply le_trans _ ((pi_colLen_zero_le S).trans hS.le)
      apply forall_lt_iff_le.mp
      intro i hi
      exact YoungDiagram.mem_iff_lt_colLen.mp (hDS (YoungDiagram.mem_iff_lt_colLen.mpr hi))
    have hWidth : D.rowLen 0 ≤ n-p := (QtSelection.rowLen_mono hDS 0).trans (by
      simpa only [hS] using pi_rowLen_zero_le S)
    have hp : p ≤ n := by simpa only [← hS, Fintype.card_fin] using Finset.card_le_univ S
    obtain ⟨U, hU, hUD⟩ := exists_pi_eq_of_fits_rectangle hp D hHeight hWidth
    refine ⟨U, hU, hUD ▸ hDS, hUD ▸ hD, (coordinateHeadSchubertIncidence_iff_pi_le U W (hU.trans hW.symm)).mpr ?_⟩
    rwa [hUD]
  · rintro ⟨U, hU, _, hDeg, hInc⟩ hEqual
    have hLT := (coordinateHeadSchubertIncidence_iff_pi_le U W (hU.trans hW.symm)).mp hInc
    rw [hEqual] at hLT
    have hSize := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hLT)
    change (pi S).card ≤ (pi U).card at hSize
    omega

end QtSelection.LR.Horn
