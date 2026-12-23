import QtSelection.Geometry.Polygraph.CommonBasisAssembly
import QtSelection.Geometry.Polygraph.InitialPrefixBasis

/-!
# Initial quotient and induction for the polygraph common basis

The first quotient is obtained by removing the first original label.
The remaining recursion descends the length of the specified added prefix.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix mem_labelPrefix prefixArrangementIdeal)

universe u

section Initial

variable (K : Type u) [Field K] (n l : ℕ)

local notation "ιsmall" => Fin (n + 1)
local notation "ι₀" => Unit ⊕ ιsmall
local notation "ι₁" => Fin (n + 2)
local notation "κ" => Fin l
local notation "A₀" => CoordinateRing K ι₀ κ
local notation "A₁" => CoordinateRing K ι₁ κ
local notation "V₀" => VerticalRing K ι₀
local notation "V₁" => VerticalRing K ι₁
local notation "J₀" => initialArrangementIdeal K ιsmall κ
local notation "J₁" => prefixArrangementIdeal K (n + 2) l 1 1 l
local notation "Q₀" => A₀ ⧸ Submodule.restrictScalars V₀ (J₀ : Submodule A₀ A₀)
local notation "Q₁" => A₁ ⧸ Submodule.restrictScalars V₁ (J₁ : Submodule A₁ A₁)
local notation "e" => initialOriginalEquiv (n + 1)
local notation "eV" => verticalRelabelEquiv K e
local notation "eA" => originalRelabelEquiv K κ e
local notation "q₀" => Ideal.Quotient.mk J₀
local notation "q₁" => Ideal.Quotient.mk J₁

private theorem initialIdeal_relabel :
    (J₀).map (eA).toRingHom = J₁ := by
  rw [initialArrangementIdeal, map_arrangementIdeal_originalRelabelEquiv]
  have h₁ : labelPrefix (n + 2) 1 = {0} := by
    ext i
    rw [mem_labelPrefix, Finset.mem_singleton]
    exact ⟨fun hi ↦ Fin.ext (Nat.lt_one_iff.mp hi), fun hi ↦ hi ▸ Nat.zero_lt_one⟩
  have h₂ : labelPrefix l l = Finset.univ := by
    ext i
    simp [i.isLt]
  rw [show J₁ = arrangementIdeal K ι₁ κ 1 (labelPrefix (n + 2) 1) (labelPrefix l l) from rfl,
    h₁, h₂, Finset.map_singleton]
  rfl

private def initialQuotientRelabel : (A₀ ⧸ J₀) ≃ₐ[K] (A₁ ⧸ J₁) :=
  Ideal.quotientEquivAlg J₀ J₁ eA (initialIdeal_relabel K n l).symm

local instance : RingHomInvPair (eV).toRingHom (eV).symm.toRingHom := RingHomInvPair.of_ringEquiv eV
local instance : RingHomInvPair (eV).symm.toRingHom (eV).toRingHom := RingHomInvPair.of_ringEquiv (eV).symm
local instance : RingHomSurjective (eV).toRingHom := ⟨(eV).surjective⟩

private def initialQuotientRelabelLinear : Q₀ ≃ₛₗ[(eV).toRingHom] Q₁ where
  toAddEquiv := (initialQuotientRelabel K n l).toAddEquiv
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective («I» := J₀)) x
    change q₁ (eA (verticalCoordinates K ι₀ κ c * a)) =
      q₁ (verticalCoordinates K ι₁ κ (eV c)) * q₁ (eA a)
    rw [map_mul, map_mul]
    congr 2
    change eA (originalCoordinates K ι₀ κ (rename (fun i : ι₀ ↦ (i, true)) c)) =
      originalCoordinates K ι₁ κ (rename (fun i : ι₁ ↦ (i, true)) (rename e c))
    rw [originalRelabelEquiv_originalCoordinates]
    change originalCoordinates K ι₁ κ
      (rename ((e).prodCongr (Equiv.refl Bool)) (rename (fun i : ι₀ ↦ (i, true)) c)) = _
    simp only [rename_rename, Function.comp_def, Equiv.prodCongr_apply]
    rfl

private theorem initialQuotientRelabelLinear_apply (a : A₀) :
    initialQuotientRelabelLinear K n l (q₀ a) = q₁ (eA a) := rfl

private theorem map_initialRadicalSup (m r k : ℕ) (hr : 0 < r) :
    ((arrangementIdeal K ι₀ κ m (initialOriginalPrefix (n + 1) r) (labelPrefix l k) ⊔ J₀).radical).map
      (eA).toRingHom = (prefixArrangementIdeal K (n + 2) l m r k ⊔ J₁).radical := by
  let L := (arrangementIdeal K ι₀ κ m (initialOriginalPrefix (n + 1) r) (labelPrefix l k) ⊔ J₀)
  have hKernel : RingHom.ker (eA).toRingHom ≤ L := by
    rw [(RingHom.injective_iff_ker_eq_bot (eA).toRingHom).mp (eA).injective]
    exact bot_le
  have hMap := Ideal.map_radical_of_surjective (f := (eA).toRingHom) (eA).surjective hKernel
  change (L.radical.map (eA).toRingHom) = _
  rw [hMap]
  dsimp only [L]
  rw [Ideal.map_sup, initialIdeal_relabel K n l, map_arrangementIdeal_originalRelabelEquiv,
    map_initialOriginalPrefix (n + 1) r hr]

/-- The smaller polygraph’s common basis supplies the first quotient basis
in the actual ordering of all original labels. -/
theorem hasHomogeneousPrefixQuotientBasis_initial
    (h : HasHomogeneousPrefixBasis K n l) : HasHomogeneousPrefixQuotientBasis K (n + 1) l J₁ := by
  obtain ⟨α, B, degrees, hDegree, hB⟩ := h
  let B₀ := initialArrangementBasis K ιsmall κ B
  let f := initialQuotientRelabelLinear K n l
  let B₁ := QtSelection.Algebra.transportBasis eV f B₀
  refine ⟨α, B₁, degrees, ?_, ?_⟩
  · intro i
    have hd : coordinateRingHomogeneousComponent K ιsmall κ horizontalDegreeWeight (degrees i) (B i) = B i :=
      (mem_horizontalDegreeModule K ιsmall κ (degrees i) (B i)).mp (hDegree i)
    obtain ⟨p, hp, hq⟩ := initialArrangementBasis_exists_homogeneousRepresentative K ιsmall κ
      horizontalDegreeWeight (degrees i) B i hd
    let a := Ideal.Quotient.mk (relations K ι₀ κ) p
    have ha : a ∈ horizontalDegreeModule K ι₀ κ (degrees i) := by
      rw [mem_horizontalDegreeModule, horizontalDegreeProjection_apply, horizontalComponent,
        coordinateRingHomogeneousComponent_mk, weightedHomogeneousComponent_eq_self hp]
    let a' := horizontalDegreeRelabel K κ e (degrees i) ⟨a, ha⟩
    refine ⟨a', ?_⟩
    change q₁ (eA a) = B₁ i
    rw [show B₁ i = f (B₀ i) from QtSelection.Algebra.transportBasis_apply eV f B₀ i,
      ← hq]
    exact (initialQuotientRelabelLinear_apply K n l a).symm
  · rintro ⟨m, r, k⟩
    let L := (prefixArrangementIdeal K (n + 2) l m.val r.val k.val ⊔ J₁).radical
    let q := ((J₁).restrictScalars V₁).mkQ
    change ∃ s, (L.restrictScalars V₁).map q = Submodule.span V₁ (B₁ '' s)
    by_cases hr : 0 < r.val
    · let m' : Fin (n + 2) := ⟨m.val - 1, by have := m.isLt; omega⟩
      let r' : Fin (n + 2) := ⟨r.val - 1, by have := r.isLt; omega⟩
      obtain ⟨s, hs⟩ := hB (m', r', k)
      have hSmall :
          (arrangementIdeal K ιsmall κ (m.val - 1) (labelPrefix (n + 1) (r.val - 1))
            (labelPrefix l k.val)).restrictScalars (VerticalRing K ιsmall) =
              Submodule.span _ (B '' s) := hs
      have hSource := initialArrangementBasis_spans_reduced_prefix K (n + 1) κ B
        m.val r.val hr (labelPrefix l k.val) s hSmall
      let L₀ := (arrangementIdeal K ι₀ κ m.val (initialOriginalPrefix (n + 1) r.val)
          (labelPrefix l k.val) ⊔ J₀).radical
      have hSource' : ((L₀.map q₀).restrictScalars V₀).map f.toLinearMap =
          Submodule.span V₁ (B₁ '' s) := by
        change ((initialPrefixQuotientIdeal K (n + 1) κ m.val r.val
          (labelPrefix l k.val)).restrictScalars V₀).map f.toLinearMap = _
        rw [hSource]
        exact QtSelection.Algebra.map_span_eq_span_transportBasis eV f B₀ s
      refine ⟨s, ?_⟩
      rw [← hSource']
      have hL : L₀.map (eA).toRingHom = L := map_initialRadicalSup K n l _ _ _ hr
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        have ha' : a ∈ L₀.map (eA).toRingHom := hL.symm ▸ ha
        obtain ⟨b, hb, rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective (eA).toRingHom (eA).surjective).mp ha'
        exact ⟨q₀ b, Ideal.mem_map_of_mem q₀ hb, initialQuotientRelabelLinear_apply K n l b⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective q₀ Ideal.Quotient.mk_surjective).mp hx
        exact ⟨eA b, hL ▸ Ideal.mem_map_of_mem (eA).toRingHom hb,
          (initialQuotientRelabelLinear_apply K n l b).symm⟩
    · have hr₀ : labelPrefix (n + 2) r.val = ∅ := by
        have hz : r.val = 0 := by omega
        ext i
        simp [hz]
      by_cases hm : m.val = 0
      · refine ⟨∅, ?_⟩
        have he : L = J₁ := by
          have hj : (J₁).IsRadical := arrangementIdeal_isRadical K ι₁ κ 1 _ _
          simp [L, hm, arrangementIdeal_zero, hj.radical]
        rw [he, Set.image_empty, Submodule.span_empty]
        exact (J₁).restrictScalars V₁ |>.mkQ_map_self
      · refine ⟨Set.univ, ?_⟩
        have he : L = ⊤ := by
          have hTop : prefixArrangementIdeal K (n + 2) l m.val r.val k.val = ⊤ :=
            arrangementIdeal_eq_top_of_card_lt K ι₁ κ m.val _ _ (by simp [hr₀, Nat.pos_of_ne_zero hm])
          simp [L, hTop]
        rw [he, Set.image_univ, B₁.span_eq]
        simp only [Submodule.restrictScalars_top, Submodule.map_top, q, Submodule.range_mkQ]
end Initial

section Induction

variable (K : Type u) [Field K]

private theorem prefixArrangementIdeal_last (n l : ℕ) :
    prefixArrangementIdeal K (n + 1) l 1 1 0 =
      Ideal.span {originalHorizontalCoordinate K (Fin (n + 1)) (Fin l) 0} := by
  have h₁ : labelPrefix (n + 1) 1 = {0} := by
    ext i
    rw [mem_labelPrefix, Finset.mem_singleton]
    exact ⟨fun hi ↦ Fin.ext (Nat.lt_one_iff.mp hi), fun hi ↦ hi ▸ Nat.zero_lt_one⟩
  have h₀ : labelPrefix l 0 = ∅ := by
    ext i
    simp
  change arrangementIdeal K (Fin (n + 1)) (Fin l) 1 (labelPrefix (n + 1) 1) (labelPrefix l 0) = _
  rw [h₁, h₀, arrangementIdeal_singleton_noAdded]

/-- The common homogeneous basis in every rank and length follows from the
middle lift. The initial and last lifts, and the starting ranks, are supplied
by the verified construction. -/
theorem hasHomogeneousPrefixBasis_of_middleLift
    (hMiddle : ∀ n l t : ℕ, 0 < n → t ≤ l → HasHomogeneousPrefixBasis K n l →
      HasHomogeneousPrefixQuotientBasis K n (l + 1)
        (prefixArrangementIdeal K (n + 1) (l + 1) 1 1 (t + 1)) →
      HasHomogeneousPrefixQuotientBasis K n (l + 1)
        (prefixArrangementIdeal K (n + 1) (l + 1) 1 1 t)) :
    ∀ n l : ℕ, HasHomogeneousPrefixBasis K n l := by
  intro n
  induction n with
  | zero => exact hasHomogeneousPrefixBasis_oneOriginal K
  | succ n ihRank =>
    intro l
    induction l with
    | zero => exact hasHomogeneousPrefixBasis_noAdded K (n + 1)
    | succ l ihLength =>
      have hInitial := hasHomogeneousPrefixQuotientBasis_initial K n (l + 1) (ihRank (l + 1))
      have hCut (j : ℕ) (hj : j ≤ l + 1) :
          HasHomogeneousPrefixQuotientBasis K (n + 1) (l + 1)
            (prefixArrangementIdeal K (n + 2) (l + 1) 1 1 (l + 1 - j)) := by
        induction j with
        | zero =>
          simpa only [Nat.sub_zero] using hInitial
        | succ j hStep =>
          have hprev := hStep (by omega)
          have he : l + 1 - j = (l + 1 - (j + 1)) + 1 := by omega
          rw [he] at hprev
          exact hMiddle (n + 1) l (l + 1 - (j + 1)) (by omega) (by omega) ihLength hprev
      have hLast := hCut (l + 1) le_rfl
      rw [Nat.sub_self, prefixArrangementIdeal_last K (n + 1) (l + 1)] at hLast
      exact hasHomogeneousPrefixBasis_of_lastPrefixQuotient K (n + 1) (l + 1) (by omega) hLast

end Induction

end QtSelection.Geometry.Polygraph
