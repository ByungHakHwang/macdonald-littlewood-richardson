import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedIncidence

/-!
# The geometric points of the ordered nested closed incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

open QuadraticChart (PlaneVar)


variable (S : Type u) [CommRing S] {L : Type u} [CommRing L] [Algebra S L]

/-- Evaluation of all the ordered coordinates distinguishes ordered tuples. -/
theorem orderedPointOf_injective {n : ℕ} :
    Function.Injective (fun p : OrderedLabel.{u} n → L × L ↦ orderedPointOf S p) := by
  intro p q hp
  unfold orderedPointOf at hp
  rw [Spec.map_inj] at hp
  have H := congrArg CommRingCat.Hom.hom hp
  funext i
  apply Prod.ext
  · simpa [orderedPointEval] using DFunLike.congr_fun H (MvPolynomial.X (i, false))
  · simpa [orderedPointEval] using DFunLike.congr_fun H (MvPolynomial.X (i, true))

omit [CommRing S] [CommRing L] [Algebra S L] in
theorem orderedAppend_prefix_final {n : ℕ} (p : OrderedLabel.{u} (n + 1) → L × L) :
    orderedAppend (fun i : OrderedLabel.{u} n ↦ p ⟨Fin.castAdd 1 i.down⟩)
      (fun _ : OrderedLabel.{u} 1 ↦ p ⟨Fin.last n⟩) = p := by
  funext i
  obtain ⟨i⟩ := i
  refine Fin.addCases ?_ ?_ i
  · intro j
    exact orderedAppend_castAdd _ _ ⟨j⟩
  · intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact orderedAppend_natAdd _ _ ⟨0⟩

omit [CommRing S] [CommRing L] [Algebra S L] in
private theorem ordered_eq_of_cycle_prefix {n : ℕ} {p q : OrderedLabel.{u} (n + 1) → L × L}
    (hCycle : orderedCycle p = orderedCycle q)
    (hPrefix : (fun i : OrderedLabel.{u} n ↦ p ⟨Fin.castAdd 1 i.down⟩) =
      (fun i : OrderedLabel.{u} n ↦ q ⟨Fin.castAdd 1 i.down⟩)) : p = q := by
  let a := fun i : OrderedLabel.{u} n ↦ q ⟨Fin.castAdd 1 i.down⟩
  have hp : p = orderedAppend a (fun _ : OrderedLabel.{u} 1 ↦ p ⟨Fin.last n⟩) :=
    (orderedAppend_prefix_final p).symm.trans
      (congrArg (fun b ↦ orderedAppend b (fun _ : OrderedLabel.{u} 1 ↦ p ⟨Fin.last n⟩)) hPrefix)
  have hq : q = orderedAppend a (fun _ : OrderedLabel.{u} 1 ↦ q ⟨Fin.last n⟩) :=
    (orderedAppend_prefix_final q).symm
  have he : p ⟨Fin.last n⟩ = q ⟨Fin.last n⟩ := by
    rw [hp, hq, orderedCycle_orderedAppend, orderedCycle_orderedAppend] at hCycle
    have hs := add_left_cancel hCycle
    simpa [orderedCycle] using hs
  exact hp.trans ((congrArg (fun c ↦ orderedAppend a (fun _ : OrderedLabel.{u} 1 ↦ c)) he).trans hq.symm)

section Field

variable [Algebra ℚ S]
variable {K : Type u} [Field K] (k : ℕ)

local notation "q₁" => isospectralToHilbert S (Nat.succ_pos k)
local notation "hn" => Nat.succ_pos (k + 1)
local notation "q₂" => isospectralToHilbert S hn
local notation "ord" => isospectralToOrderedPoints S hn
local notation "prefix" => orderedFirstBlockMap S (k + 1) 1
local notation "LSpec" => Spec (CommRingCat.of K)
local notation "X₁" => isospectralHilbertScheme S (Nat.succ_pos k)
local notation "X₂" => isospectralHilbertScheme S hn

/-- If two geometric ordered points have the same Hilbert ideal and the
same labels except for their last label, all their labels agree. -/
theorem isospectralFieldPoint_eq_of_hilbert_prefix (x y : LSpec ⟶ X₂)
    (hG : x ≫ q₂ = y ≫ q₂)
    (hPrefix : x ≫ ord ≫ prefix = y ≫ ord ≫ prefix) : x = y := by
  let _ : Algebra S K := affinePointAlgebra (x ≫ isospectralToBase S hn)
  have hx : x ≫ isospectralToBase S hn = Spec.algebraMap S K :=
    (affinePointAlgebra_map (x ≫ isospectralToBase S hn)).symm
  have hy : y ≫ isospectralToBase S hn = Spec.algebraMap S K := by
    change y ≫ q₂ ≫ hilbertToBase S ((k + 1) + 1) = _
    rw [← Category.assoc, ← hG, Category.assoc]
    exact hx
  have ho (z : LSpec ⟶ X₂) (hz : z ≫ isospectralToBase S hn = Spec.algebraMap S K) :
      (z ≫ ord) ≫ orderedPointToBase S ((k + 1) + 1) = Spec.algebraMap S K :=
    ((Category.assoc _ _ _).trans (congrArg (z ≫ ·) (isospectralToOrderedPoints_comp_toBase S hn))).trans hz
  obtain ⟨p, hp⟩ := exists_orderedPointOf_eq_of_over_base S (x ≫ ord) (ho x hx)
  obtain ⟨q, hq⟩ := exists_orderedPointOf_eq_of_over_base S (y ≫ ord) (ho y hy)
  let G := familyOfAffineHilbertPoint S ((k + 1) + 1) (x ≫ q₂)
  have hF : familyToFerrers (S := S) hn G = x ≫ q₂ :=
    familyOfAffineHilbertPoint_classifies S ((k + 1) + 1) (x ≫ q₂) ((Category.assoc _ _ _).trans hx)
  have hc₁ := (hasIsospectralLift_family_iff S hn G p).mp ⟨x, hF.symm, hp⟩
  have hc₂ := (hasIsospectralLift_family_iff S hn G q).mp ⟨y, hG.symm.trans hF.symm, hq⟩
  have hCycle := (orderedPointForm_eq_iff p q).mp (hc₁.symm.trans hc₂)
  have hP : orderedPointOf S p ≫ prefix = orderedPointOf S q ≫ prefix :=
    (congrArg (· ≫ prefix) hp).symm.trans
      ((Category.assoc _ _ _).trans
        (hPrefix.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ prefix) hq))))
  have hEval := (orderedPointOf_comp_orderedFirstBlockMap S (k + 1) 1 p).symm.trans
    (hP.trans (orderedPointOf_comp_orderedFirstBlockMap S (k + 1) 1 q))
  have hpq := ordered_eq_of_cycle_prefix hCycle (orderedPointOf_injective S hEval)
  exact isospectral_hom_ext S hn hG (hp.trans ((congrArg (orderedPointOf S) hpq).trans hq.symm))

/-- A field point of the smaller and larger ordered Hilbert schemes is
in the nested incidence exactly when their prefixes agree and the actual
ideals have the required inclusion. -/
theorem exists_orderedNestedFirst_fieldPoint
    (x : LSpec ⟶ X₁) (y : LSpec ⟶ X₂)
    (hBase : x ≫ isospectralToBase S (Nat.succ_pos k) = y ≫ isospectralToBase S hn)
    (hPrefix : x ≫ isospectralToOrderedPoints S (Nat.succ_pos k) = y ≫ ord ≫ prefix)
    (hI : (familyOfAffineHilbertPoint S ((k + 1) + 1) (y ≫ q₂)).ideal ≤
      (familyOfAffineHilbertPoint S (k + 1) (x ≫ q₁)).ideal) :
    ∃ p : LSpec ⟶ orderedNestedFirstScheme S k,
      p ≫ orderedNestedFirstToSmall S k = x ∧ p ≫ orderedNestedFirstToLarge S k = y := by
  let b := pullback.lift (x ≫ q₁) (y ≫ q₂)
    ((Category.assoc _ _ _).trans (hBase.trans (Category.assoc _ _ _).symm))
  have hF : nestedHilbertFirstFamily S (k + 1) ((k + 1) + 1) b =
      familyOfAffineHilbertPoint S (k + 1) (x ≫ q₁) :=
    congrArg (familyOfAffineHilbertPoint S (k + 1)) (pullback.lift_fst _ _ _)
  have hG : nestedHilbertSecondFamily S (k + 1) ((k + 1) + 1) b =
      familyOfAffineHilbertPoint S ((k + 1) + 1) (y ≫ q₂) :=
    congrArg (familyOfAffineHilbertPoint S ((k + 1) + 1)) (pullback.lift_snd _ _ _)
  obtain ⟨a, ha, _⟩ := (nestedHilbert_existsUnique_affine_lift_iff S (k + 1) ((k + 1) + 1) b).mpr
    (by rw [hF, hG]; exact hI)
  have ha₁ : a ≫ nestedHilbertFirstProjection S (k + 1) ((k + 1) + 1) = x ≫ q₁ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) ha).trans (pullback.lift_fst _ _ _))
  have ha₂ : a ≫ nestedHilbertSecondProjection S (k + 1) ((k + 1) + 1) = y ≫ q₂ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) ha).trans (pullback.lift_snd _ _ _))
  let p := orderedNestedFirstLift S k a x ha₁
  let z := p ≫ orderedNestedFirstToLarge S k
  refine ⟨p, orderedNestedFirstLift_comp_toSmall S k a x ha₁, ?_⟩
  apply isospectralFieldPoint_eq_of_hilbert_prefix S k z y
  · calc
      z ≫ q₂ = (p ≫ orderedNestedFirstToNested S k) ≫
          nestedHilbertSecondProjection S (k + 1) ((k + 1) + 1) :=
        (Category.assoc _ _ _).trans
          ((congrArg (p ≫ ·) (orderedNestedFirstToLarge_toHilbert S k)).trans (Category.assoc _ _ _).symm)
      _ = y ≫ q₂ :=
        (congrArg (· ≫ nestedHilbertSecondProjection S (k + 1) ((k + 1) + 1))
          (orderedNestedFirstLift_comp_toNested S k a x ha₁)).trans ha₂
  · calc
      z ≫ ord ≫ prefix = p ≫ orderedNestedFirstFullOrder S k ≫ prefix :=
        (Category.assoc p _ _).trans
          (congrArg (p ≫ ·) ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ prefix) (orderedNestedFirstToLarge_toOrdered S k))))
      _ = (p ≫ orderedNestedFirstToSmall S k) ≫ isospectralToOrderedPoints S (Nat.succ_pos k) :=
        (congrArg (p ≫ ·) (orderedNestedFirstFullOrder_first S k)).trans (Category.assoc _ _ _).symm
      _ = y ≫ ord ≫ prefix :=
        (congrArg (· ≫ isospectralToOrderedPoints S (Nat.succ_pos k))
          (orderedNestedFirstLift_comp_toSmall S k a x ha₁)).trans hPrefix

end Field

end QtSelection.Geometry.MonomialChart.Atlas
