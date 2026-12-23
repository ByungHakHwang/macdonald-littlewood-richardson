import QtSelection.LR.Horn.Spectra.SchubertTrace
import QtSelection.LR.Horn.Spectra.KyFanPrefix

/-!
# Two opposing incidence conditions

A common subspace for increasing and decreasing flags can be found by
inducting on the ambient dimension. Split off the first line of the
increasing flag with a complement containing all steps of the decreasing
flag that omit the line. The two induced flags on the complement are
again complete.
-/

noncomputable section

namespace QtSelection.LR.Horn

private theorem finrank_sup_of_disjoint {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {P Q : Submodule ℂ E} (h : Disjoint P Q) :
    Module.finrank ℂ ↥(P ⊔ Q) = Module.finrank ℂ P + Module.finrank ℂ Q := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [h.eq_bot, finrank_bot, add_zero] at he
  exact he

private theorem finrank_comap_subtype_inf {E : Type*} [AddCommGroup E] [Module ℂ E]
    (H P : Submodule ℂ E) :
    Module.finrank ℂ (P.comap H.subtype) = Module.finrank ℂ ↥(H ⊓ P) := by
  rw [← Submodule.finrank_map_subtype_eq H (P.comap H.subtype), Submodule.map_comap_subtype]

private theorem finrank_inf_map_subtype {E : Type*} [AddCommGroup E] [Module ℂ E]
    (H P : Submodule ℂ E) (X : Submodule ℂ H) :
    Module.finrank ℂ ↥(X.map H.subtype ⊓ P) =
      Module.finrank ℂ ↥(X ⊓ P.comap H.subtype) := by
  rw [← Submodule.finrank_map_subtype_eq H (X ⊓ P.comap H.subtype),
    Submodule.map_inf _ Subtype.val_injective, Submodule.map_comap_subtype, ← inf_assoc,
    inf_eq_left.mpr (Submodule.map_subtype_le H X)]

/-- An increasing and a decreasing complete flag admit a common
subspace at any specified increasing sequence of positions. -/
theorem exists_submodule_of_opposite_flag_dimensions {E : Type*} [AddCommGroup E]
    [Module ℂ E] [FiniteDimensional ℂ E] {n r : ℕ} (hDim : Module.finrank ℂ E = n)
    (F G : ℕ → Submodule ℂ E) (hF : Monotone F) (hG : Antitone G)
    (hFdim : ∀ a, Module.finrank ℂ (F a) = min a n)
    (hGdim : ∀ a, Module.finrank ℂ (G a) = n - a)
    (s : Fin r → ℕ) (hs : StrictMono s) (hsn : ∀ i, s i < n) :
    ∃ W : Submodule ℂ E, Module.finrank ℂ W = r ∧ ∀ i : Fin r,
      i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ F (s i + 1)) ∧
        r - i.val ≤ Module.finrank ℂ ↥(W ⊓ G (s i)) := by
  induction n generalizing E r with
  | zero =>
    cases r with
    | zero => exact ⟨⊥, finrank_bot ℂ E, fun i ↦ i.elim0⟩
    | succ r => exact (Nat.not_lt_zero _ (hsn 0)).elim
  | succ n ih =>
    cases r with
    | zero => exact ⟨⊥, finrank_bot ℂ E, fun i ↦ i.elim0⟩
    | succ r =>
      classical
      let L := F 1
      have hL : Module.finrank ℂ L = 1 := by simp [L, hFdim]
      have hG0 : G 0 = ⊤ := Submodule.eq_top_of_finrank_eq (by simp [hGdim, hDim])
      let j := Nat.findGreatest (fun a ↦ L ≤ G a) n
      have hj : j ≤ n := Nat.findGreatest_le _
      have hL0 : L ≤ G 0 := hG0 ▸ le_top
      have hLj : L ≤ G j :=
        Nat.findGreatest_spec (P := fun a ↦ L ≤ G a) (Nat.zero_le n) hL0
      have hLnext : ¬ L ≤ G (j + 1) := by
        intro h
        by_cases h' : j + 1 ≤ n
        · have hj' : j + 1 ≤ j := Nat.le_findGreatest (P := fun a ↦ L ≤ G a) h' h
          omega
        · have hlg := Submodule.finrank_mono h
          rw [hL, hGdim] at hlg
          omega
      have hDisj : Disjoint (G (j + 1)) L := by
        by_contra h
        have hNotBot : G (j + 1) ⊓ L ≠ ⊥ := fun he ↦ h (disjoint_iff.mpr he)
        have hPos : 0 < Module.finrank ℂ ↥(G (j + 1) ⊓ L) :=
          Nat.pos_of_ne_zero (fun hz ↦ hNotBot (Submodule.finrank_eq_zero.mp hz))
        have he : G (j + 1) ⊓ L = L :=
          Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
        exact hLnext (he ▸ inf_le_left)
      obtain ⟨H, hsub, hHL⟩ := hDisj.exists_isCompl
      have hH : Module.finrank ℂ H = n := by
        have h := Submodule.finrank_add_eq_of_isCompl hHL
        omega
      have hPlus (P : Submodule ℂ E) (hLP : L ≤ P) :
          Module.finrank ℂ ↥(H ⊓ P) + 1 = Module.finrank ℂ P := by
        have he : L ⊔ H ⊓ P = P := by
          rw [← sup_inf_assoc_of_le H hLP, hHL.symm.sup_eq_top, top_inf_eq]
        have h := finrank_sup_of_disjoint (hHL.symm.disjoint.mono_right
          (inf_le_left : H ⊓ P ≤ H))
        rw [he, hL, add_comm] at h
        exact h.symm
      let F' (a : ℕ) := (F (a + 1)).comap H.subtype
      let q (a : ℕ) := if a < j then a else a + 1
      let G' (a : ℕ) := (G (q a)).comap H.subtype
      have hq : Monotone q := by
        intro a b hab
        by_cases ha : a < j <;> by_cases hb : b < j <;> simp [q, ha, hb] <;> omega
      have hqa (a : ℕ) : a ≤ q a := by
        by_cases ha : a < j <;> simp [q, ha]
      have hF'mono : Monotone F' := fun _ _ hab ↦ Submodule.comap_mono (hF (by omega))
      have hG'anti : Antitone G' := fun _ _ hab ↦ Submodule.comap_mono (hG (hq hab))
      have hF'dim (a : ℕ) : Module.finrank ℂ (F' a) = min a n := by
        change Module.finrank ℂ ((F (a + 1)).comap H.subtype) = _
        rw [finrank_comap_subtype_inf]
        have he := hPlus (F (a + 1)) (hF (by omega))
        rw [hFdim] at he
        omega
      have hG'dim (a : ℕ) : Module.finrank ℂ (G' a) = n - a := by
        change Module.finrank ℂ ((G (q a)).comap H.subtype) = _
        rw [finrank_comap_subtype_inf]
        by_cases ha : a < j
        · have he := hPlus (G a) (hLj.trans (hG ha.le))
          rw [hGdim] at he
          rw [show q a = a from ite_eq_left ha]
          omega
        · have he : G (a + 1) ≤ H := (hG (by omega)).trans hsub
          rw [show q a = a + 1 from ite_eq_right ha, inf_eq_right.mpr he, hGdim]
          omega
      have hHead (X : Submodule ℂ H) {a : ℕ} (ha : 0 < a) :
          Module.finrank ℂ ↥(X.map H.subtype ⊓ F (a + 1)) =
            Module.finrank ℂ ↥(X ⊓ F' (a - 1 + 1)) := by
        have he : a - 1 + 1 = a := by omega
        rw [he, finrank_inf_map_subtype]
      have hTail (X : Submodule ℂ H) {a : ℕ} (ha : j < a) :
          Module.finrank ℂ ↥(X.map H.subtype ⊓ G a) =
            Module.finrank ℂ ↥(X ⊓ G' (a - 1)) := by
        have he : q (a - 1) = a := by
          rw [show q (a-1) = (if a - 1 < j then a - 1 else a - 1 + 1) from rfl,
            ite_eq_right (by omega)]
          omega
        rw [finrank_inf_map_subtype]
        change _ = Module.finrank ℂ ↥(X ⊓ (G (q (a - 1))).comap H.subtype)
        rw [he]
      by_cases hfirst : s 0 ≤ j
      · let s' (i : Fin r) := s i.succ - 1
        have hspos (i : Fin r) : 0 < s i.succ := Nat.zero_le _ |>.trans_lt
          (hs (Fin.succ_pos i))
        have hs' : StrictMono s' := by
          intro a b hab
          have h := hs (Fin.succ_lt_succ_iff.mpr hab)
          have hh := hspos a
          change s a.succ - 1 < s b.succ - 1
          omega
        have hsn' (i : Fin r) : s' i < n := by
          have h := hsn i.succ
          have hh := hspos i
          change s i.succ - 1 < n
          omega
        obtain ⟨X, hX, hFlag⟩ := ih hH F' G' hF'mono hG'anti hF'dim hG'dim s' hs' hsn'
        let Y := X.map H.subtype
        have hY : Y ≤ H := Submodule.map_subtype_le H X
        let W := L ⊔ Y
        have hDisj' : Disjoint L Y := hHL.symm.disjoint.mono_right hY
        have hRank : Module.finrank ℂ W = r + 1 := by
          change Module.finrank ℂ ↥(L ⊔ Y) = _
          rw [finrank_sup_of_disjoint hDisj', hL]
          change 1 + Module.finrank ℂ (X.map H.subtype) = _
          rw [Submodule.finrank_map_subtype_eq, hX, Nat.add_comm]
        have hAdd (P : Submodule ℂ E) (hP : L ≤ P) :
            Module.finrank ℂ ↥(W ⊓ P) = 1 + Module.finrank ℂ ↥(Y ⊓ P) := by
          change Module.finrank ℂ ↥((L ⊔ Y) ⊓ P) = _
          rw [sup_inf_assoc_of_le _ hP,
            finrank_sup_of_disjoint (hDisj'.mono_right inf_le_left), hL]
        refine ⟨W, hRank, fun i ↦ ⟨?_, ?_⟩⟩
        · rw [hAdd _ (hF (by omega))]
          refine Fin.cases ?_ (fun k ↦ ?_) i
          · simp
          · have h := (hFlag k).1
            change k.succ.val + 1 ≤ 1 + Module.finrank ℂ ↥(X.map H.subtype ⊓ F (s k.succ + 1))
            rw [hHead X (hspos k)]
            change k.val + 1 ≤ Module.finrank ℂ ↥(X ⊓ F' (s k.succ - 1 + 1)) at h
            simp only [Fin.val_succ]
            omega
        · by_cases ht : s i ≤ j
          · rw [hAdd _ (hLj.trans (hG ht))]
            by_cases hi : i.val < r
            · let k : Fin r := ⟨i.val, hi⟩
              have hk : i < k.succ := by change i.val < i.val + 1; omega
              have hkVal : (k : ℕ) = i.val := rfl
              have hqle : s i ≤ q (s' k) := by
                have hlt := hs hk
                exact (show s i ≤ s' k from Nat.le_pred_of_lt hlt).trans (hqa _)
              have hInf : r - k.val ≤ Module.finrank ℂ ↥(Y ⊓ G (q (s' k))) := by
                have h := (hFlag k).2
                change _ ≤ Module.finrank ℂ ↥(X.map H.subtype ⊓ G (q (s' k)))
                rw [finrank_inf_map_subtype]
                exact h
              have hBound := hInf.trans (Submodule.finrank_mono (inf_le_inf_left Y (hG hqle)))
              omega
            · omega
          · have hi : i ≠ 0 := fun he ↦ ht (he ▸ hfirst)
            let k := i.pred hi
            have hk : k.succ = i := Fin.succ_pred _ _
            have hkVal : k.val + 1 = i.val := by simpa only [Fin.val_succ] using congrArg Fin.val hk
            have h := (hFlag k).2
            have hTail' := hTail X (show j < s i from Nat.lt_of_not_ge ht)
            change Module.finrank ℂ ↥(Y ⊓ G (s i)) =
              Module.finrank ℂ ↥(X ⊓ G' (s i - 1)) at hTail'
            change r - k.val ≤ Module.finrank ℂ ↥(X ⊓ G' (s k.succ - 1)) at h
            rw [hk, ← hTail'] at h
            have hBound := h.trans (Submodule.finrank_mono
              (inf_le_inf_right (G (s i)) (show Y ≤ W from le_sup_right)))
            omega
      · have hAbove (i : Fin (r + 1)) : j < s i :=
          (Nat.lt_of_not_ge hfirst).trans_le (hs.monotone (Fin.zero_le i))
        let s' (i : Fin (r + 1)) := s i - 1
        have hs' : StrictMono s' := by
          intro a b hab
          have h := hs hab
          have hh := hAbove a
          change s a - 1 < s b - 1
          omega
        have hsn' (i : Fin (r + 1)) : s' i < n := by
          have h := hsn i
          have hh := hAbove i
          change s i - 1 < n
          omega
        obtain ⟨X, hX, hFlag⟩ := ih hH F' G' hF'mono hG'anti hF'dim hG'dim s' hs' hsn'
        refine ⟨X.map H.subtype, (Submodule.finrank_map_subtype_eq H X).trans hX, fun i ↦ ⟨?_, ?_⟩⟩
        · rw [hHead X (Nat.zero_le j |>.trans_lt (hAbove i))]
          exact (hFlag i).1
        · rw [hTail X (hAbove i)]
          exact (hFlag i).2

private theorem card_spectralPrefix_all (n a : ℕ) :
    (spectralPrefix n a).card = min a n := by
  by_cases h : a ≤ n
  · rw [card_spectralPrefix h, min_eq_left h]
  · have he : spectralPrefix n a = Finset.univ := by
      ext i
      simp [i.isLt.trans_le (Nat.le_of_not_ge h)]
    rw [he, Finset.card_univ, Fintype.card_fin, min_eq_right (Nat.le_of_not_ge h)]

private theorem position_spectralPrefix {n r : ℕ} (h : r ≤ n) (i : Fin r) :
    (spectralPrefix n r).orderEmbOfFin (card_spectralPrefix h) i = Fin.castLE h i := by
  have he : (fun j : Fin r ↦ Fin.castLE h j) =
      (spectralPrefix n r).orderEmbOfFin (card_spectralPrefix h) :=
    Finset.orderEmbOfFin_unique _ (fun j ↦ (mem_spectralPrefix _).mpr j.isLt)
      (fun _ _ hj ↦ hj)
  exact (congrFun he i).symm

/-- The Lidskii–Wielandt inequality for an arbitrary subset of the
eigenvalues and the corresponding number of leading eigenvalues of the
other input. -/
theorem hermitianSpectra_sum_le_add_spectralPrefix {n : ℕ} {α β γ : Fin n → ℝ}
    (h : HermitianSpectra α β γ) (S : Finset (Fin n)) :
    (∑ k ∈ S, γ k) ≤ (∑ i ∈ S, α i) + ∑ j ∈ spectralPrefix n S.card, β j := by
  obtain ⟨A, B, hA, hB, rfl, rfl, rfl⟩ := h
  let E := EuclideanSpace ℂ (Fin n)
  let hC := hA.add hB
  let F (a : ℕ) : Submodule ℂ E := spectralSubspace hC (spectralPrefix n a)
  let G (a : ℕ) : Submodule ℂ E := spectralSubspace hA (spectralPrefix n a)ᶜ
  have hF : Monotone F := fun _ _ hab ↦ Submodule.span_mono (Set.image_mono
    (fun _ hi ↦ (mem_spectralPrefix _).mpr ((mem_spectralPrefix _).mp hi |>.trans_le hab)))
  have hG : Antitone G := fun _ _ hab ↦ Submodule.span_mono (Set.image_mono
    (fun _ hi ↦ Finset.mem_compl.mpr (fun hx ↦ Finset.mem_compl.mp hi
      ((mem_spectralPrefix _).mpr ((mem_spectralPrefix _).mp hx |>.trans_le hab)))))
  have hFdim (a : ℕ) : Module.finrank ℂ (F a) = min a n :=
    (finrank_spectralSubspace _ _).trans (card_spectralPrefix_all n a)
  have hGdim (a : ℕ) : Module.finrank ℂ (G a) = n - a := by
    change Module.finrank ℂ (spectralSubspace hA (spectralPrefix n a)ᶜ) = _
    rw [finrank_spectralSubspace, Finset.card_compl, Fintype.card_fin, card_spectralPrefix_all]
    omega
  let s (i : Fin S.card) := (position S i).val
  have hs : StrictMono s := fun _ _ hi ↦ (position S).strictMono hi
  obtain ⟨W, hW, hWG⟩ := exists_submodule_of_opposite_flag_dimensions
    finrank_euclideanSpace_fin F G hF hG hFdim hGdim s hs (fun i ↦ (position S i).isLt)
  have hCard : S.card ≤ n := by simpa using S.card_le_univ
  let T := spectralPrefix n S.card
  let e := (S.orderIsoOfFin rfl).toEquiv
  let u := Fin.revPerm.trans e
  let v := Fin.revPerm.trans (T.orderIsoOfFin (card_spectralPrefix hCard)).toEquiv
  refine classical_sum_le_of_spectralSubspace_finrank hA hB S T S hW u v e ?_ ?_ ?_
  · intro i
    have he : (u i).val = position S i.rev := rfl
    have hSet : (spectralPrefix n (s i.rev))ᶜ = Finset.Ici (u i).val := by
      ext j
      rw [Finset.mem_compl, mem_spectralPrefix, Finset.mem_Ici, he]
      exact not_lt
    have hDim := (hWG i.rev).2
    change S.card - i.rev.val ≤
      Module.finrank ℂ ↥(W ⊓ spectralSubspace hA (spectralPrefix n (s i.rev))ᶜ) at hDim
    rw [hSet] at hDim
    have hIndex : i.val + 1 ≤ S.card - i.rev.val := by
      rw [Fin.val_rev]
      omega
    exact hIndex.trans hDim
  · intro i
    have he : ((v i).val).val = i.rev.val := by
      change ((T.orderEmbOfFin (card_spectralPrefix hCard) i.rev) : ℕ) = i.rev.val
      rw [position_spectralPrefix hCard]
      rfl
    let Btail := spectralSubspace hB (Finset.Ici (v i).val)
    have hBtail : Module.finrank ℂ Btail = n - i.rev.val := by
      change Module.finrank ℂ (spectralSubspace hB (Finset.Ici (v i).val)) = _
      rw [finrank_spectralSubspace, Fin.card_Ici, he]
    have hDim := finrank_inf_add_ge W Btail
    rw [hW, hBtail] at hDim
    have hBound (d : ℕ) (hd : S.card + (n - i.rev.val) ≤ n + d) : i.val + 1 ≤ d := by
      rw [Fin.val_rev] at hd
      have hi := i.isLt
      omega
    exact hBound _ hDim
  · intro i
    have hSet : spectralPrefix n (s i + 1) = Finset.Iic (e i).val := by
      ext j
      rw [mem_spectralPrefix, Finset.mem_Iic]
      change j.val < s i + 1 ↔ j.val ≤ s i
      omega
    have hDim := (hWG i).1
    change i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ spectralSubspace hC (spectralPrefix n (s i + 1))) at hDim
    rwa [hSet] at hDim

/-- An initial segment of indices has empty index diagram. -/
theorem pi_spectralPrefix {n r : ℕ} (h : r ≤ n) : pi (spectralPrefix n r) = ⊥ := by
  apply YoungDiagram.rowLen_injective
  funext i
  let T := spectralPrefix n r
  have hBot : (⊥ : YoungDiagram).rowLen i = 0 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, YoungDiagram.cells_bot]
    simp
  rw [hBot]
  change (pi T).rowLen i = 0
  by_cases hi : i < T.card
  · let a : Fin T.card := ⟨i, hi⟩
    have hp (j : Fin T.card) : (position T j).val = j.val := by
      let e := Fin.cast (card_spectralPrefix h) j
      have he : position T j = T.orderEmbOfFin (card_spectralPrefix h) e := by
        exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).mpr rfl
      rw [he, position_spectralPrefix h]
      rfl
    change (pi T).rowLen a.val = 0
    rw [rowLen_pi, hp, Nat.sub_self]
  · exact rowLen_pi_eq_zero T (Nat.le_of_not_gt hi)

/-- Classical Horn necessity in any ambient dimension when the right
index diagram is empty. -/
theorem hermitianSpectra_classical_pi_bot_right {n : ℕ} {α β γ : Fin n → ℝ}
    (h : HermitianSpectra α β γ) (U V L : Finset (Fin n))
    (hUL : U.card = L.card) (hVL : V.card = L.card)
    (hV : pi V = ⊥) (hPos : 0 < coefficient (pi U) (pi V) (pi L)) :
    (∑ k ∈ L, γ k) ≤ (∑ i ∈ U, α i) + ∑ j ∈ V, β j := by
  classical
  rw [hV, coefficient_bot_right] at hPos
  have hLU : pi L = pi U := by
    split_ifs at hPos with he
    · exact he
    · omega
  have hL : L = U := eq_of_pi_eq_of_card_eq hLU hUL.symm
  have hCard : L.card ≤ n := by simpa using L.card_le_univ
  have hP : V = spectralPrefix n L.card := eq_of_pi_eq_of_card_eq
    (hV.trans (pi_spectralPrefix hCard).symm) (hVL.trans (card_spectralPrefix hCard).symm)
  simpa only [hL, hP, ← hUL] using hermitianSpectra_sum_le_add_spectralPrefix h L

/-- Classical Horn necessity in any ambient dimension when the left
index diagram is empty. -/
theorem hermitianSpectra_classical_pi_bot_left {n : ℕ} {α β γ : Fin n → ℝ}
    (h : HermitianSpectra α β γ) (U V L : Finset (Fin n))
    (hUL : U.card = L.card) (hVL : V.card = L.card)
    (hU : pi U = ⊥) (hPos : 0 < coefficient (pi U) (pi V) (pi L)) :
    (∑ k ∈ L, γ k) ≤ (∑ i ∈ U, α i) + ∑ j ∈ V, β j := by
  classical
  have hPos' : 0 < coefficient (pi V) (pi U) (pi L) := by
    rw [hU, coefficient_bot_left] at hPos
    rw [hU, coefficient_bot_right]
    exact hPos
  rw [add_comm]
  exact hermitianSpectra_classical_pi_bot_right ((hermitianSpectra_comm α β γ).mp h)
    V U L hVL hUL hU hPos'

end QtSelection.LR.Horn
