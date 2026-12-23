import QtSelection.Geometry.Polygraph.OneCollisionPrefixRestriction
import QtSelection.Geometry.Polygraph.OneActiveArrangementSum

/-!
# Haiman's lattice argument on the locus with at most one collision
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [LinearOrder ι] [LinearOrder κ]
variable (l r : ι) (hlr : l < r)

/-- The original labels outside a distinguished pair. -/
abbrev OutsideOriginalPair {ι : Type*} (l r : ι) := {j : ι // j ≠ l ∧ j ≠ r}

local notation "α" => OutsideOriginalPair l r
local notation "e" => splitOriginalPair l r hlr.ne
local notation "group" => oneActiveGrouping α (Fin 2) ∘ e

section Groups

set_option quotPrecheck false
set_option hygiene false
local notation "β" => OutsideAdded g
local notation "γ" => InsideAdded g
local notation "d" => splitGroupedAdded g
local notation "F" => Set.ofPred (fun f : κ → ι ↦ group ∘ f = g)
local notation "Q" => AssignmentFamilyCoordinateRing K ι κ F
local notation "q" => assignmentFamilyQuotientMap K ι κ F
local notation "E" => oneCollisionComponentPresentation K e g
local notation "W" => CoordinateRing K (Fin 2) γ
local notation "P" => MvPolynomial (α × Bool) W
local notation "V" => VerticalRing K (Fin 2)
local notation "I" m:max original:max added:max =>
  Ideal.map (AlgHom.toRingHom q) (filteredArrangementIdeal K ι κ m original added F)
local notation "L" m:max original:max added:max =>
  oneActiveArrangementDecomposition K α (Fin 2) β γ (groupedOutsideValue g)
    (Finset.toLeft (Finset.map (Equiv.toEmbedding d) added))
    (Finset.toRight (Finset.map (Equiv.toEmbedding d) added))
    m (Finset.map (Equiv.toEmbedding e) original)
set_option hygiene true

variable [Finite κ]
variable (g : κ → OutsideOriginalPair l r ⊕ Unit)

theorem groupedPrefixArrangement_sup_isRadical
    (m₁ m₂ : ℕ) (original₁ original₂ : Finset ι) (added₁ added₂ : Finset κ)
    (ho₁ : IsLowerSet (original₁ : Set ι)) (ho₂ : IsLowerSet (original₂ : Set ι))
    (ha₁ : IsLowerSet (added₁ : Set κ)) (ha₂ : IsLowerSet (added₂ : Set κ)) :
    ((I m₁ original₁ added₁) ⊔ (I m₂ original₂ added₂)).IsRadical := by
  classical
  let : Finite γ := Finite.of_injective (fun i : γ ↦ i.val) Subtype.val_injective
  let : Fintype γ := Fintype.ofFinite γ
  let T : Ideal Q := (I m₁ original₁ added₁) ⊔ (I m₂ original₂ added₂)
  have hMap : T.map (E).toRingHom = (L m₁ original₁ added₁) ⊔ (L m₂ original₂ added₂) := by
    change (I m₁ original₁ added₁ ⊔ I m₂ original₂ added₂).map (E).toRingHom = _
    rw [Ideal.map_sup, map_oneCollisionFamilyIdeal_eq_decomposition, map_oneCollisionFamilyIdeal_eq_decomposition]
  have hRad : (T.map (E).toRingHom).IsRadical := hMap.symm ▸
    oneActiveArrangementDecomposition_sup_isRadical K α β γ (groupedOutsideValue g) m₁ m₂ _ _ _ _ _ _
      (isLowerSet_toRight_splitOriginalPair l r hlr original₁ ho₁)
      (isLowerSet_toRight_splitOriginalPair l r hlr original₂ ho₂)
      (isLowerSet_toRight_splitGroupedAdded g added₁ ha₁) (isLowerSet_toRight_splitGroupedAdded g added₂ ha₂)
  have he := hRad.comap (E).toRingHom
  rwa [Ideal.comap_map_of_bijective (E).toRingHom (E).bijective] at he

theorem groupedPrefixArrangement_iInf_sup_eq {η : Type*}
    (m : η → ℕ) (original : η → Finset ι) (added : η → Finset κ)
    (m₀ : ℕ) (original₀ : Finset ι) (added₀ : Finset κ)
    (ho : ∀ i, IsLowerSet (original i : Set ι)) (ha : ∀ i, IsLowerSet (added i : Set κ))
    (ho₀ : IsLowerSet (original₀ : Set ι)) (ha₀ : IsLowerSet (added₀ : Set κ)) :
    (⨅ i, I (m i) (original i) (added i)) ⊔ (I m₀ original₀ added₀) =
      ⨅ i, (I (m i) (original i) (added i)) ⊔ (I m₀ original₀ added₀) := by
  classical
  let : Finite γ := Finite.of_injective (fun i : γ ↦ i.val) Subtype.val_injective
  let : Fintype γ := Fintype.ofFinite γ
  let d₀ := (Fintype.orderIsoFinOfCardEq γ (rfl : Fintype.card γ = Fintype.card γ)).symm
  let b := polynomialCoefficientBasis W (α × Bool) (RankTwo.lowerSetCanonicalBasis K d₀)
  let relabel := (E).toRingEquiv.idealComapOrderIso.symm
  have hRelabel (m' : ℕ) (o' : Finset ι) (a' : Finset κ) :
      relabel (I m' o' a') = L m' o' a' :=
    map_oneCollisionFamilyIdeal_eq_decomposition K e g m' o' a'
  apply relabel.injective
  simp only [OrderIso.map_sup, OrderIso.map_iInf, hRelabel]
  have hSpan (m' : ℕ) (o' : Finset ι) (a' : Finset κ)
      (hO : IsLowerSet (o' : Set ι)) (hA : IsLowerSet (a' : Set κ)) :
      ∃ s, (L m' o' a').restrictScalars V = basisSubsetSpan b s :=
    oneActiveArrangementDecomposition_eq_basisSubsetSpan K α β γ (groupedOutsideValue g) d₀
      _ _ _ _ (isLowerSet_toRight_splitOriginalPair l r hlr o' hO)
      (isLowerSet_toRight_splitGroupedAdded g a' hA)
  choose s hs using fun i ↦ hSpan (m i) (original i) (added i) (ho i) (ha i)
  obtain ⟨t, ht⟩ := hSpan m₀ original₀ added₀ ho₀ ha₀
  apply Submodule.restrictScalars_injective V
  have hSup (X Y : Ideal P) : (X ⊔ Y).restrictScalars V =
      X.restrictScalars V ⊔ Y.restrictScalars V := Submodule.restrictScalars_sup V _ _
  rw [hSup, restrictScalars_ideal_iInf_eq_basisSubsetSpan W (α × Bool) b _ s hs, ht]
  have hJ (i : η) : ((L (m i) (original i) (added i)) ⊔ (L m₀ original₀ added₀)).restrictScalars V =
      basisSubsetSpan b (s i ∪ t) := by
    rw [hSup, hs, ht, basisSubsetSpan_union]
  rw [restrictScalars_ideal_iInf_eq_basisSubsetSpan W (α × Bool) b _ _ hJ,
    basisSubsetSpan_iInter]
  simpa only [basisSubsetSpan_union, basisSubsetSpan_iInter] using basisSubsetSpan_iInf_sup b s t

end Groups

variable [Finite ι] [Finite κ]
variable (S : Type*) [CommRing S] [Algebra (OrderedRing K ι) S]
variable (D : Submonoid (OrderedRing K ι)) [hLoc : IsLocalization D S]

local notation "U" => S ⊗[OrderedRing K ι] CoordinateRing K ι κ
local notation "u" => familyTensorInclude K ι κ S
local instance oneCollisionArrangementLatticeCommRing : CommRing U := Algebra.TensorProduct.instCommRing

variable (hSeparated : ∀ ⦃i j : ι⦄,
  (oneActiveGrouping (OutsideOriginalPair l r) (Fin 2) ∘ splitOriginalPair l r hlr.ne) i ≠
    (oneActiveGrouping (OutsideOriginalPair l r) (Fin 2) ∘ splitOriginalPair l r hlr.ne) j →
  IsUnit (algebraMap (OrderedRing K ι) S (X (i, true) - X (j, true))))

include l r hlr D hLoc hSeparated in
/-- A sum of two prefix arrangement ideals is radical on a vertical open with
at most the indicated pair of colliding labels. -/
theorem oneCollision_arrangementIdeal_sup_isRadical
    (m₁ m₂ : ℕ) (original₁ original₂ : Finset ι) (added₁ added₂ : Finset κ)
    (ho₁ : IsLowerSet (original₁ : Set ι)) (ho₂ : IsLowerSet (original₂ : Set ι))
    (ha₁ : IsLowerSet (added₁ : Set κ)) (ha₂ : IsLowerSet (added₂ : Set κ)) :
    (((arrangementIdeal K ι κ m₁ original₁ added₁) ⊔
        (arrangementIdeal K ι κ m₂ original₂ added₂)).map u).IsRadical := by
  apply localized_arrangementIdeal_sup_isRadical_of_grouped K ι κ S D group hSeparated
  intro g
  rw [Ideal.map_sup]
  exact groupedPrefixArrangement_sup_isRadical K ι κ l r hlr g
    m₁ m₂ original₁ original₂ added₁ added₂ ho₁ ho₂ ha₁ ha₂

include l r hlr D hLoc hSeparated in
/-- Joining a prefix ideal distributes over finite intersections of prefix
ideals on the one-collision open. -/
theorem oneCollision_arrangementIdeal_iInf_sup_eq {η : Type*} [Finite η]
    (m : η → ℕ) (original : η → Finset ι) (added : η → Finset κ)
    (m₀ : ℕ) (original₀ : Finset ι) (added₀ : Finset κ)
    (ho : ∀ i, IsLowerSet (original i : Set ι)) (ha : ∀ i, IsLowerSet (added i : Set κ))
    (ho₀ : IsLowerSet (original₀ : Set ι)) (ha₀ : IsLowerSet (added₀ : Set κ)) :
    let J (i : η) := (arrangementIdeal K ι κ (m i) (original i) (added i)).map u
    let L := (arrangementIdeal K ι κ m₀ original₀ added₀).map u
    (⨅ i, J i) ⊔ L = ⨅ i, J i ⊔ L :=
  localized_arrangementIdeal_iInf_sup_eq_of_grouped K ι κ S D group hSeparated m original added
    m₀ original₀ added₀ (fun g ↦ groupedPrefixArrangement_iInf_sup_eq K ι κ l r hlr g m original
      added m₀ original₀ added₀ ho ha ho₀ ha₀)

end QtSelection.Geometry.Polygraph
