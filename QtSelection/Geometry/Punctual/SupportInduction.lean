import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FieldBlocks

/-!
# Induction by separating the support of plane families

The characteristic cycle of a positive-length geometric plane family either
consists of a single centre or decomposes into two disjoint positive blocks.
The two blocks are actual embedded families and the first is punctual.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open CycleForm QuadraticChart MvPolynomial

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Every finite plane family over an algebraically closed field has a
characteristic cycle of the prescribed length. -/
theorem exists_planeFamily_cycle {n : ℕ} (F : AffineFamily PlaneVar K n) :
    ∃ C : Multiset (K × K), C.card = n ∧ planeFamilyForm F = cyclePolynomial C := by
  let Q := Plane (R := K) ⧸ F.ideal
  let B := Module.finBasis K Q
  let x : Q := Ideal.Quotient.mk F.ideal (X PlaneVar.x)
  let y : Q := Ideal.Quotient.mk F.ideal (X PlaneVar.y)
  obtain ⟨C, hC, hCycle⟩ := exists_cycle_of_commute
    (Algebra.leftMulMatrix B x) (Algebra.leftMulMatrix B y)
    ((Commute.all _ _).map (Algebra.leftMulMatrix B))
  let p : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  have hDim := F.rankAtStalk_eq p
  rw [Module.rankAtStalk_eq_finrank_of_free] at hDim
  change Module.finrank K Q = n at hDim
  rw [Fintype.card_fin] at hC
  exact ⟨C, hC.trans hDim, hCycle⟩

omit [IsAlgClosed K] in
private theorem orderedPointForm_const (n : ℕ) (c : K × K) :
    orderedPointForm (fun _ : OrderedLabel.{u} n ↦ c) = cyclePolynomial (Multiset.replicate n c) := by
  simp [orderedPointForm, orderedCycle]

/-- A positive-length plane family is punctual or is the disjoint union of
a punctual positive block and a nonempty complementary block. The cycles
give ordered labels for both blocks with disjoint supports. -/
theorem planeFamily_punctual_or_disjointUnion {n : ℕ} (hn : 0 < n) (F : AffineFamily PlaneVar K n) :
    (∃ c : K × K, planeFamilyForm F = orderedPointForm (fun _ : OrderedLabel.{u} n ↦ c)) ∨
      ∃ (r s : ℕ) (_ : 0 < r) (_ : 0 < s) (hLength : r + s = n)
        (G : AffineFamily PlaneVar K r) (H : AffineFamily PlaneVar K s)
        (hCop : IsCoprime G.ideal H.ideal) (c : K × K) (q : OrderedLabel.{u} s → K × K),
        F = cast (congrArg (AffineFamily PlaneVar K) hLength) (G.disjointUnion H hCop) ∧
          planeFamilyForm G = orderedPointForm (fun _ : OrderedLabel.{u} r ↦ c) ∧
          planeFamilyForm H = orderedPointForm q ∧ ∀ j, c ≠ q j := by
  classical
  obtain ⟨C, hCard, hForm⟩ := exists_planeFamily_cycle F
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp (hCard ▸ hn : 0 < C.card)
  by_cases hAll : ∀ a ∈ C, a = c
  · left
    have hC : C = Multiset.replicate n c :=
      (Multiset.eq_replicate_card.mpr hAll).trans (congrArg (fun m ↦ Multiset.replicate m c) hCard)
    exact ⟨c, hForm.trans (by rw [hC, orderedPointForm_const])⟩
  · right
    push Not at hAll
    obtain ⟨d, hd, hdc⟩ := hAll
    let P := C.filter (fun a ↦ a = c)
    let R := C.filter (fun a ↦ a ≠ c)
    have hSplit : P + R = C := Multiset.filter_add_not (fun a ↦ a = c) C
    have hLength : P.card + R.card = n :=
      (Multiset.card_add P R).symm.trans ((congrArg Multiset.card hSplit).trans hCard)
    have hPosP : 0 < P.card := Multiset.card_pos_iff_exists_mem.mpr ⟨c, Multiset.mem_filter.mpr ⟨hc, rfl⟩⟩
    have hPosR : 0 < R.card := Multiset.card_pos_iff_exists_mem.mpr ⟨d, Multiset.mem_filter.mpr ⟨hd, hdc⟩⟩
    have hDisjoint : Disjoint P R := by
      apply Multiset.disjoint_left.mpr
      intro a ha hb
      exact (Multiset.mem_filter.mp hb).2 (Multiset.mem_filter.mp ha).2
    have hSplitForm : planeFamilyForm F = cyclePolynomial (P + R) := by
      rw [hSplit]
      exact hForm
    clear hCard
    subst n
    obtain ⟨⟨G, H⟩, ⟨hCop, hIdeal, hG, hH⟩, _⟩ :=
      existsUnique_planeFamily_blocks F (D := P) (E := R) rfl rfl hDisjoint hSplitForm
    obtain ⟨q, hq⟩ := exists_orderedCycle_eq R (n := R.card) rfl
    refine ⟨P.card, R.card, hPosP, hPosR, rfl, G, H, hCop, c, q, ?_, ?_, ?_, ?_⟩
    · exact AffineFamily.ext hIdeal.symm
    · have hP : P = Multiset.replicate P.card c :=
        Multiset.eq_replicate_card.mpr (fun a ha ↦ (Multiset.mem_filter.mp ha).2)
      exact hG.trans ((congrArg cyclePolynomial hP).trans (orderedPointForm_const P.card c).symm)
    · exact hH.trans (congrArg cyclePolynomial hq.symm)
    · intro j
      have hj : q j ∈ R := hq ▸ Multiset.mem_map.mpr ⟨j, by simp, rfl⟩
      exact ((Multiset.mem_filter.mp hj).2).symm

/-- Induct on the length of geometric plane families using the punctual
case and the disjoint union of two strictly shorter families. -/
theorem planeFamily_punctual_disjoint_induction
    (P : ∀ n, AffineFamily PlaneVar K n → Prop)
    (hPunctual : ∀ n, 0 < n → ∀ (F : AffineFamily PlaneVar K n) (c : K × K),
      planeFamilyForm F = orderedPointForm (fun _ : OrderedLabel.{u} n ↦ c) → P n F)
    (hDisjoint : ∀ r s, 0 < r → 0 < s → ∀ (G : AffineFamily PlaneVar K r)
      (H : AffineFamily PlaneVar K s) (hCop : IsCoprime G.ideal H.ideal)
      (c : K × K) (q : OrderedLabel.{u} s → K × K),
      planeFamilyForm G = orderedPointForm (fun _ : OrderedLabel.{u} r ↦ c) →
      planeFamilyForm H = orderedPointForm q → (∀ j, c ≠ q j) →
      P r G → P s H → P (r + s) (G.disjointUnion H hCop))
    (n : ℕ) (hn : 0 < n) (F : AffineFamily PlaneVar K n) : P n F := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases planeFamily_punctual_or_disjointUnion hn F with
      ⟨c, hc⟩ | ⟨r, s, hr, hs, rfl, G, H, hCop, c, q, rfl, hG, hH, hSep⟩
    · exact hPunctual n hn F c hc
    · exact hDisjoint r s hr hs G H hCop c q hG hH hSep
        (ih r (Nat.lt_add_of_pos_right hs) hr G) (ih s (Nat.lt_add_of_pos_left hr) hs H)

end QtSelection.Geometry.MonomialChart.Atlas
