import QtSelection.Geometry.Polygraph.OneCollisionArrangementLattice

/-!
# The local radicality inputs for the middle and final basis lifts
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing K ι κ
local notation "B" => OrderedRing K ι
local notation "u" => familyTensorInclude K ι κ S
local notation "U" => S ⊗[B] A
local notation "denominators" => Submonoid.map (RingHom.toMonoidHom (algebraMap B A)) D
set_option hygiene true

variable (K : Type*) [Field K] (ι κ : Type*) [LinearOrder ι] [LinearOrder κ] [Finite ι] [Finite κ]
variable (l r : ι) (hlr : l < r)

variable (S : Type*) [CommRing S] [Algebra (OrderedRing K ι) S]
variable (D : Submonoid (OrderedRing K ι)) [hLoc : IsLocalization D S]

local instance oneCollisionPrefixRadicalsCommRing : CommRing U := Algebra.TensorProduct.instCommRing

attribute [local instance] Algebra.TensorProduct.rightAlgebra

include D hLoc in
omit [Finite ι] [Finite κ] [LinearOrder ι] [LinearOrder κ] in
private theorem oneCollision_map_iInf {η : Type*} [Finite η] (I : η → Ideal A) :
    (⨅ i, I i).map u = ⨅ i, (I i).map u := by
  let : IsLocalization denominators U := IsLocalization.tensorRight S D
  let : Fintype η := Fintype.ofFinite η
  simp only [← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (IsLocalization.mapFrameHom denominators U) _ _

include D hLoc in
omit [Finite ι] [Finite κ] [LinearOrder ι] [LinearOrder κ] in
private theorem oneCollision_map_radical (I : Ideal A) :
    I.radical.map u = (I.map u).radical := by
  let : IsLocalization denominators U := IsLocalization.tensorRight S D
  exact IsLocalization.map_radical denominators U I

variable (hSeparated : ∀ ⦃i j : ι⦄,
  (oneActiveGrouping (OutsideOriginalPair l r) (Fin 2) ∘ splitOriginalPair l r hlr.ne) i ≠
    (oneActiveGrouping (OutsideOriginalPair l r) (Fin 2) ∘ splitOriginalPair l r hlr.ne) j →
  IsUnit (algebraMap (OrderedRing K ι) S (X (i, true) - X (j, true))))

variable {η : Type*} [Finite η] (m : η → ℕ) (original : η → Finset ι) (added : η → Finset κ)
variable (ho : ∀ i, IsLowerSet (original i : Set ι)) (ha : ∀ i, IsLowerSet (added i : Set κ))

local notation "I" i:max => arrangementIdeal K ι κ (m i) (original i) (added i)

include l r hlr D hLoc hSeparated ho ha in
/-- Local radicality for the final basis lift, with any finite selection of
prefix arrangements. -/
theorem oneCollision_arrangementIdeal_iInf_sup_isRadical
    (m₀ : ℕ) (original₀ : Finset ι) (added₀ : Finset κ)
    (ho₀ : IsLowerSet (original₀ : Set ι)) (ha₀ : IsLowerSet (added₀ : Set κ)) :
    (((⨅ i, I i) ⊔ arrangementIdeal K ι κ m₀ original₀ added₀).map u).IsRadical := by
  rw [Ideal.map_sup, oneCollision_map_iInf K ι κ S D,
    oneCollision_arrangementIdeal_iInf_sup_eq K ι κ l r hlr S D hSeparated m original added
      m₀ original₀ added₀ ho ha ho₀ ha₀]
  apply Ideal.isRadical_iInf
  intro i
  rw [← Ideal.map_sup]
  exact oneCollision_arrangementIdeal_sup_isRadical K ι κ l r hlr S D hSeparated _ _ _ _ _ _
    (ho i) ho₀ (ha i) ha₀

include l r hlr D hLoc hSeparated ho ha in
/-- Local radicality for the middle basis lift, with earlier and later prefix
cuts and with the intervening reduced intersections. -/
theorem oneCollision_radical_iInf_sup_of_nested
    (m₀ m₁ : ℕ) (original₀ original₁ : Finset ι) (added₀ added₁ : Finset κ)
    (ho₀ : IsLowerSet (original₀ : Set ι)) (ho₁ : IsLowerSet (original₁ : Set ι))
    (ha₀ : IsLowerSet (added₀ : Set κ)) (ha₁ : IsLowerSet (added₁ : Set κ))
    (hNested : arrangementIdeal K ι κ m₀ original₀ added₀ ≤ arrangementIdeal K ι κ m₁ original₁ added₁) :
    (((⨅ i, ((I i) ⊔ arrangementIdeal K ι κ m₀ original₀ added₀).radical) ⊔
        arrangementIdeal K ι κ m₁ original₁ added₁).map u).IsRadical := by
  let J₀ := arrangementIdeal K ι κ m₀ original₀ added₀
  let J₁ := arrangementIdeal K ι κ m₁ original₁ added₁
  have hRad (i : η) : (((I i) ⊔ J₀).radical).map u = ((I i) ⊔ J₀).map u := by
    rw [oneCollision_map_radical K ι κ S D]
    exact (oneCollision_arrangementIdeal_sup_isRadical K ι κ l r hlr S D hSeparated _ _ _ _ _ _
      (ho i) ho₀ (ha i) ha₀).radical
  change (((⨅ i, ((I i) ⊔ J₀).radical) ⊔ J₁).map u).IsRadical
  rw [Ideal.map_sup, oneCollision_map_iInf K ι κ S D]
  simp only [hRad, Ideal.map_sup]
  have hDist : (⨅ i, (I i).map u ⊔ J₀.map u) =
      (⨅ i, (I i).map u) ⊔ J₀.map u :=
    (oneCollision_arrangementIdeal_iInf_sup_eq K ι κ l r hlr S D hSeparated m original added
      m₀ original₀ added₀ ho ha ho₀ ha₀).symm
  have hJoin : J₀.map u ⊔ J₁.map u = J₁.map u :=
    sup_eq_right.mpr (Ideal.map_mono hNested)
  rw [hDist, sup_assoc, hJoin,
    ← oneCollision_map_iInf K ι κ S D, ← Ideal.map_sup]
  exact oneCollision_arrangementIdeal_iInf_sup_isRadical K ι κ l r hlr S D hSeparated m original added
    ho ha m₁ original₁ added₁ ho₁ ha₁

end QtSelection.Geometry.Polygraph
