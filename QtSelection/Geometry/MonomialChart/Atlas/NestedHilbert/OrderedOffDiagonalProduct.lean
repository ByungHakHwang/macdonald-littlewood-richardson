import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedDisjointPullback
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedRelabel
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalDiagonal

/-!
# Off-diagonal separated products for the ordered nested projection
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

private theorem exists_fin_block_permutation {j : ℕ} (p : Fin (j + 2) → Prop)
    (hp : ∃ i, p i) (hl : ¬ p (Fin.last (j + 1))) :
    ∃ n m : ℕ, ∃ h : n + m = j + 2, 0 < n ∧ 0 < m ∧
      ∃ σ : Equiv.Perm (Fin (j + 2)),
        σ (Fin.last (j + 1)) = Fin.last (j + 1) ∧
        (∀ i : Fin n, p (σ (Fin.cast h (Fin.castAdd m i)))) ∧
        (∀ i : Fin m, ¬ p (σ (Fin.cast h (Fin.natAdd n i)))) := by
  classical
  let L := {i // p i}
  let R := {i // ¬ p i}
  let n := Fintype.card L
  let m := Fintype.card R
  let t : R := ⟨Fin.last (j + 1), hl⟩
  have hn : 0 < n := Fintype.card_pos_iff.mpr (by
    obtain ⟨i, hi⟩ := hp
    exact ⟨⟨i, hi⟩⟩)
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨t⟩
  have h : n + m = j + 2 := by
    simpa only [n, m, Fintype.card_sum, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sumCompl p)
  let i₀ : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  let e := Fintype.equivFin R
  let r := (Equiv.swap i₀ (e t)).trans e.symm
  let σ := (finCongr h.symm).trans (finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Fintype.equivFin L).symm r).trans (Equiv.sumCompl p)))
  have hL (i : Fin n) : σ (Fin.cast h (Fin.castAdd m i)) =
      ((Fintype.equivFin L).symm i).val := by
    change σ ((finCongr h) (finSumFinEquiv (Sum.inl i))) = _
    simp [σ, Equiv.sumCompl]
    rfl
  have hR (i : Fin m) : σ (Fin.cast h (Fin.natAdd n i)) = (r i).val := by
    change σ ((finCongr h) (finSumFinEquiv (Sum.inr i))) = _
    simp [σ, Equiv.sumCompl]
    rfl
  have hlast : Fin.cast h (Fin.natAdd n i₀) = Fin.last (j + 1) := by
    apply Fin.ext
    change n + (m - 1) = j + 1
    omega
  refine ⟨n, m, h, hn, hm, σ, ?_, ?_, ?_⟩
  · calc
      _ = σ (Fin.cast h (Fin.natAdd n i₀)) := congrArg σ hlast.symm
      _ = (r i₀).val := hR i₀
      _ = _ := by
        change (e.symm ((Equiv.swap i₀ (e t)) i₀)).val = t.val
        rw [Equiv.swap_apply_left]
        exact congrArg Subtype.val (e.symm_apply_apply t)
  · intro i
    rw [hL]
    exact ((Fintype.equivFin L).symm i).property
  · intro i
    rw [hR]
    exact (r i).property

variable (K : Type u) [Field K]

/-- A vertical off-diagonal tuple can be ordered into two vertically
separated blocks while preserving its final label. -/
theorem exists_orderedVerticalOffDiagonal_block {j : ℕ} (x : orderedPointSpace K (j + 2))
    (hx : x ∈ orderedVerticalOffDiagonalOpen K (j + 1)) :
    ∃ n m : ℕ, ∃ h : n + m = j + 2, 0 < n ∧ 0 < m ∧
      ∃ σ : Equiv.Perm (OrderedLabel.{u} (j + 2)),
        σ ⟨Fin.last (j + 1)⟩ = ⟨Fin.last (j + 1)⟩ ∧
        ∀ (i : Fin n) (l : Fin m),
          X (σ ⟨Fin.cast h (Fin.castAdd m i)⟩, true) -
            X (σ ⟨Fin.cast h (Fin.natAdd n l)⟩, true) ∉ x.asIdeal := by
  let y (i : Fin (j + 2)) := Ideal.Quotient.mk x.asIdeal (X (ULift.up i, true))
  have hd (i r : Fin (j + 2)) : y i = y r ↔
      X (ULift.up i, true) - X (ULift.up r, true) ∈ x.asIdeal := by
    calc
      _ ↔ y i - y r = 0 := sub_eq_zero.symm
      _ ↔ _ := by
        dsimp only [y]
        rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨i, hi⟩ := (mem_orderedVerticalOffDiagonalOpen_iff K (j + 1) x).mp hx
  have hy : y i.castSucc ≠ y (Fin.last (j + 1)) :=
    fun he ↦ hi ((hd i.castSucc (Fin.last (j + 1))).mp he)
  obtain ⟨n, m, h, hn, hm, σ, hs, hL, hR⟩ := exists_fin_block_permutation
    (fun i ↦ y i ≠ y (Fin.last (j + 1))) ⟨i.castSucc, hy⟩ (fun h' ↦ h' rfl)
  refine ⟨n, m, h, hn, hm, Equiv.ulift.symm.permCongr σ, ?_, ?_⟩
  · exact congrArg ULift.up hs
  · intro l r
    have hn' := hL l
    have hm' := not_ne_iff.mp (hR r)
    have neq : y (σ (Fin.cast h (Fin.castAdd m l))) ≠
        y (σ (Fin.cast h (Fin.natAdd n r))) := fun h' ↦ hn' (h'.trans hm')
    exact fun hmem ↦ neq ((hd _ _).mpr hmem)

private theorem orderedPointRelabel_mem_separated_of_cross_vertical {n m : ℕ}
    (x : orderedPointSpace K (n + m)) (σ : Equiv.Perm (OrderedLabel.{u} (n + m)))
    (h : ∀ (i : Fin n) (j : Fin m),
      X (σ ⟨Fin.castAdd m i⟩, true) - X (σ ⟨Fin.natAdd n j⟩, true) ∉ x.asIdeal) :
    orderedPointRelabel K σ x ∈ orderedBlocksSeparatedOpen K n m := by
  apply (mem_orderedBlocksSeparatedOpen_iff K _).mpr
  intro i j
  right
  let ren := MvPolynomial.rename (R := K) (fun ij : OrderedLabel.{u} (n + m) × Bool ↦ (σ ij.1, ij.2))
  change ren (orderedCrossDifference K i j true) ∉ x.asIdeal
  simpa only [ren, orderedCrossDifference, map_sub, MvPolynomial.rename_X] using h i.down j.down

variable [Algebra ℚ K]

section RelabelRestriction

variable {j : ℕ}

local notation "hL" => Nat.succ_pos (j + 1)
local notation "P" => isospectralHilbertScheme K hL
local notation "Y" => orderedNestedFirstScheme K j
local notation "g" => orderedNestedFirstToLarge K j

private theorem orderedNestedRelabel_restrict_isPullback
    (R : P ≅ P) (E : Y ≅ Y) (hrel : E.hom ≫ g = g ≫ R.hom)
    {V W : (P).Opens} (hW : W ≤ R.hom ⁻¹ᵁ V) :
    ∃ (s : (g ⁻¹ᵁ W : Scheme) ⟶ (g ⁻¹ᵁ V : Scheme)) (t : (W : Scheme) ⟶ (V : Scheme)),
      Flat t ∧ IsPullback (g ∣_ W) s t (g ∣_ V) := by
  let r := R.hom
  let e := E.hom
  have hs : g ⁻¹ᵁ W ≤ e ⁻¹ᵁ (g ⁻¹ᵁ V) := by
    change g ⁻¹ᵁ W ≤ E.hom ⁻¹ᵁ (g ⁻¹ᵁ V)
    rw [← Scheme.Hom.comp_preimage, hrel, Scheme.Hom.comp_preimage]
    exact (g).preimage_mono hW
  let s := e.resLE (g ⁻¹ᵁ V) (g ⁻¹ᵁ W) hs
  let t := r.resLE V W hW
  have hS : s ≫ (g ⁻¹ᵁ V).ι = (g ⁻¹ᵁ W).ι ≫ e := Scheme.Hom.resLE_comp_ι e hs
  have hT : t ≫ V.ι = W.ι ≫ r := Scheme.Hom.resLE_comp_ι r hW
  have hSq : (g ∣_ W) ≫ t = s ≫ (g ∣_ V) := by
    apply (cancel_mono V.ι).mp
    calc
      _ = ((g ⁻¹ᵁ W).ι ≫ g) ≫ r := by
        rw [Category.assoc, hT, ← Category.assoc, morphismRestrict_ι]
      _ = ((g ⁻¹ᵁ W).ι ≫ e) ≫ g := by
        rw [Category.assoc, Category.assoc]
        exact congrArg ((g ⁻¹ᵁ W).ι ≫ ·) hrel.symm
      _ = _ := by rw [Category.assoc s, morphismRestrict_ι, ← Category.assoc s, hS]
  have : IsIso r := R.isIso_hom
  have : IsIso e := E.isIso_hom
  have hIso : IsPullback g e r g := IsPullback.of_vert_isIso ⟨hrel.symm⟩
  refine ⟨s, t, ?_, (IsPullback.paste_vert_iff (isPullback_morphismRestrict g V) hSq).mp ?_⟩
  · dsimp only [t]
    infer_instance
  · rw [hS, hT]
    exact (isPullback_morphismRestrict g W).paste_vert hIso

private theorem exists_relabelOffDiagonalOpen (x : P)
    (hx : x ∈ orderedIsospectralVerticalOffDiagonalOpen K j)
    (σ : Equiv.Perm (OrderedLabel.{u} (j + 2)))
    (hσ : σ ⟨Fin.last (j + 1)⟩ = ⟨Fin.last (j + 1)⟩)
    {V : (P).Opens} (hV : (isospectralRelabelIso K hL σ).hom x ∈ V) :
    ∃ W : (P).Opens, x ∈ W ∧ W ≤ orderedIsospectralVerticalOffDiagonalOpen K j ∧
      ∃ (s : (g ⁻¹ᵁ W : Scheme) ⟶ (g ⁻¹ᵁ V : Scheme)) (t : (W : Scheme) ⟶ (V : Scheme)),
        Flat t ∧ IsPullback (g ∣_ W) s t (g ∣_ V) := by
  let W := orderedIsospectralVerticalOffDiagonalOpen K j ⊓
    (isospectralRelabelIso K hL σ).hom ⁻¹ᵁ V
  exact ⟨W, ⟨hx, hV⟩, inf_le_left, orderedNestedRelabel_restrict_isPullback K
    (isospectralRelabelIso K hL σ) (orderedNestedRelabelIso K j σ hσ)
    (orderedNestedRelabelIso_hom_toLarge K j σ hσ) inf_le_right⟩

end RelabelRestriction

variable [IsAlgClosed K]

private def hasSmallerLocalProjection {j : ℕ}
    (x : isospectralHilbertScheme K (Nat.succ_pos (j + 1))) : Prop :=
  ∃ W : (isospectralHilbertScheme K (Nat.succ_pos (j + 1))).Opens,
    x ∈ W ∧ W ≤ orderedIsospectralVerticalOffDiagonalOpen K j ∧
      (IsIso (orderedNestedFirstToLarge K j ∣_ W) ∨
        ∃ k < j,
          ∃ (s : (orderedNestedFirstToLarge K j ⁻¹ᵁ W : Scheme) ⟶ orderedNestedFirstScheme K k)
            (t : (W : Scheme) ⟶ isospectralHilbertScheme K (Nat.succ_pos (k + 1))),
            Flat t ∧
              IsPullback (orderedNestedFirstToLarge K j ∣_ W) s t (orderedNestedFirstToLarge K k))

omit [IsAlgClosed K] in
private theorem isospectralRelabel_mem_separated_of_cross_vertical {n m : ℕ} (h : 0 < n + m)
    (x : isospectralHilbertScheme K h) (σ : Equiv.Perm (OrderedLabel.{u} (n + m)))
    (hc : ∀ (i : Fin n) (j : Fin m),
      X (σ ⟨Fin.castAdd m i⟩, true) - X (σ ⟨Fin.natAdd n j⟩, true) ∉
        (isospectralToOrderedPoints K h x).asIdeal) :
    (isospectralRelabelIso K h σ).hom x ∈ isospectralBlocksSeparatedOpen (n := n) (m := m) K h := by
  let a := (isospectralRelabelIso K h σ).hom
  let b := isospectralToOrderedPoints K h
  let c := orderedPointRelabel K σ
  have he : b (a x) = c (b x) := calc
    _ = (a ≫ b) x := (Scheme.Hom.comp_apply a b x).symm
    _ = (b ≫ c) x := congrArg (fun f : isospectralHilbertScheme K h ⟶ orderedPointSpace K (n + m) ↦
      f x) (isospectralRelabelIso_hom_toOrderedPoints K h σ)
    _ = _ := Scheme.Hom.comp_apply b c x
  change b (a x) ∈ orderedBlocksSeparatedOpen K n m
  exact he.symm ▸ orderedPointRelabel_mem_separated_of_cross_vertical K (n := n) (m := m) (b x) σ hc

private theorem hasSmallerLocalProjection_of_lengthOne {j : ℕ}
    (x : isospectralHilbertScheme K (Nat.succ_pos (j + 1)))
    (hx : x ∈ orderedIsospectralVerticalOffDiagonalOpen K j)
    (σ : Equiv.Perm (OrderedLabel.{u} (j + 2)))
    (hσ : σ ⟨Fin.last (j + 1)⟩ = ⟨Fin.last (j + 1)⟩)
    (hV : (isospectralRelabelIso K (Nat.succ_pos (j + 1)) σ).hom x ∈
      isospectralBlocksSeparatedOpen (n := j + 1) (m := 1) K (Nat.succ_pos (j + 1))) :
    hasSmallerLocalProjection K (j := j) x := by
  obtain ⟨W, hxW, hW, s, t, _, hp⟩ := exists_relabelOffDiagonalOpen K (j := j) x hx σ hσ hV
  exact ⟨W, hxW, hW, Or.inl
    (hp.isIso_fst_of_isIso (orderedNestedLengthOneSeparated_restrict_isIso K j))⟩

private theorem hasSmallerLocalProjection_of_block {n k : ℕ} (hn : 0 < n)
    (x : isospectralHilbertScheme K (Nat.succ_pos (n + k + 1)))
    (hx : x ∈ orderedIsospectralVerticalOffDiagonalOpen K (n + k))
    (σ : Equiv.Perm (OrderedLabel.{u} (n + k + 2)))
    (hσ : σ ⟨Fin.last (n + k + 1)⟩ = ⟨Fin.last (n + k + 1)⟩)
    (hV : (isospectralRelabelIso K (Nat.succ_pos (n + k + 1)) σ).hom x ∈
      isospectralBlocksSeparatedOpen (n := n) (m := k + 2) K (Nat.add_pos_left hn (k + 2))) :
    hasSmallerLocalProjection K (j := n + k) x := by
  obtain ⟨W, hxW, hW, s, t, ht, hp⟩ := exists_relabelOffDiagonalOpen K (j := n + k) x hx σ hσ hV
  obtain ⟨a, ha⟩ := orderedNestedBlocksSeparated_restrict_isPullback K hn k
  refine ⟨W, hxW, hW, Or.inr ⟨k, by omega, s ≫ a,
    t ≫ isospectralBlocksSeparatedToRight K hn k, ?_, ?_⟩⟩
  · exact Flat.comp t (isospectralBlocksSeparatedToRight K hn k)
  · exact hp.paste_vert ha

/-- Near every point off the common vertical-coordinate locus, the larger
ordered nested projection is either an isomorphism or a flat base change of a
projection with a strictly smaller larger length. -/
theorem exists_orderedNestedOffDiagonal_restrict {j : ℕ}
    (x : isospectralHilbertScheme K (Nat.succ_pos (j + 1)))
    (hx : x ∈ orderedIsospectralVerticalOffDiagonalOpen K j) :
    ∃ W : (isospectralHilbertScheme K (Nat.succ_pos (j + 1))).Opens,
      x ∈ W ∧ W ≤ orderedIsospectralVerticalOffDiagonalOpen K j ∧
        (IsIso (orderedNestedFirstToLarge K j ∣_ W) ∨
          ∃ k < j,
            ∃ (s : (orderedNestedFirstToLarge K j ⁻¹ᵁ W : Scheme) ⟶ orderedNestedFirstScheme K k)
              (t : (W : Scheme) ⟶ isospectralHilbertScheme K (Nat.succ_pos (k + 1))),
              Flat t ∧
                IsPullback (orderedNestedFirstToLarge K j ∣_ W) s t (orderedNestedFirstToLarge K k)) := by
  change hasSmallerLocalProjection K (j := j) x
  obtain ⟨n, m, h, hn, hm, σ, hσ, hc⟩ := exists_orderedVerticalOffDiagonal_block K _ hx
  rcases (show m = 1 ∨ ∃ k, m = k + 2 by
    by_cases h₁ : m = 1
    · exact Or.inl h₁
    · exact Or.inr ⟨m - 2, by omega⟩) with rfl | ⟨k, rfl⟩
  · have hn' : n = j + 1 := by omega
    subst n
    apply hasSmallerLocalProjection_of_lengthOne K (j := j) x hx σ hσ
    exact isospectralRelabel_mem_separated_of_cross_vertical K (n := j + 1) (m := 1)
      (Nat.succ_pos (j + 1)) x σ (by simpa only [Fin.cast_eq_self] using hc)
  · have hj : j = n + k := by omega
    subst j
    apply hasSmallerLocalProjection_of_block K (n := n) (k := k) hn x hx σ hσ
    exact isospectralRelabel_mem_separated_of_cross_vertical K (n := n) (m := k + 2)
      (Nat.add_pos_left hn (k + 2)) x σ (fun i l ↦ hc i l)

end QtSelection.Geometry.MonomialChart.Atlas
