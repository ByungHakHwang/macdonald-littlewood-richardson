import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FixedFiberBlockIso
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberSchemeRelabel

/-!
# Relabelling the two blocks of a fixed Hilbert fibre

A permutation restricting to the two standard label blocks acts on the
factorization by the two restricted permutations. Comparison takes place
in the full ordered fibre so it also gives preservation of the cut.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart MvPolynomial

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

/-- Actual relabelling at a fixed embedded Hilbert point. -/
def isospectralFamilyFiberRelabelMap {r : ℕ} (hr : 0 < r) (A : AffineFamily PlaneVar K r)
    (σ : Equiv.Perm (OrderedLabel.{u} r)) :
    isospectralFamilyFiber K hr A ⟶ isospectralFamilyFiber K hr A :=
  pullback.lift (isospectralFamilyFiberToField K hr A)
    (pullback.snd _ _ ≫ (isospectralRelabelIso K hr σ).hom) (by
      rw [Category.assoc, isospectralRelabelIso_hom_toHilbert, pullback.condition])

@[reassoc]
theorem isospectralFamilyFiberRelabelMap_toField {r : ℕ} (hr : 0 < r) (A : AffineFamily PlaneVar K r)
    (σ : Equiv.Perm (OrderedLabel.{u} r)) :
    isospectralFamilyFiberRelabelMap K hr A σ ≫ isospectralFamilyFiberToField K hr A =
      isospectralFamilyFiberToField K hr A := pullback.lift_fst _ _ _

@[reassoc]
theorem isospectralFamilyFiberRelabelMap_toOrdered {r : ℕ} (hr : 0 < r) (A : AffineFamily PlaneVar K r)
    (σ : Equiv.Perm (OrderedLabel.{u} r)) :
    isospectralFamilyFiberRelabelMap K hr A σ ≫ isospectralFamilyFiberToOrderedPoints K hr A =
      isospectralFamilyFiberToOrderedPoints K hr A ≫ orderedPointRelabel K σ := by
  simp only [isospectralFamilyFiberRelabelMap, isospectralFamilyFiberToOrderedPoints,
    pullback.lift_snd_assoc, Category.assoc, isospectralRelabelIso_hom_toOrderedPoints]

private theorem isospectralFamilyFiber_hom_ext {r : ℕ} (hr : 0 < r) (A : AffineFamily PlaneVar K r)
    {T : Scheme.{u}} {f g : T ⟶ isospectralFamilyFiber K hr A}
    (hBase : f ≫ isospectralFamilyFiberToField K hr A = g ≫ isospectralFamilyFiberToField K hr A)
    (hOrd : f ≫ isospectralFamilyFiberToOrderedPoints K hr A = g ≫ isospectralFamilyFiberToOrderedPoints K hr A) :
    f = g := by
  apply pullback.hom_ext hBase
  apply isospectral_hom_ext K hr
  · simp only [Category.assoc, ← pullback.condition]
    simp only [← Category.assoc]
    exact congrArg (· ≫ familyToFerrers (S := K) hr A) hBase
  · simpa only [Category.assoc] using hOrd

theorem isospectralFamilyFiberRelabelMap_one {r : ℕ} (hr : 0 < r) (A : AffineFamily PlaneVar K r) :
    isospectralFamilyFiberRelabelMap K hr A 1 = 𝟙 (isospectralFamilyFiber K hr A) := by
  apply isospectralFamilyFiber_hom_ext K hr A
  · rw [isospectralFamilyFiberRelabelMap_toField, Category.id_comp]
  · rw [isospectralFamilyFiberRelabelMap_toOrdered, orderedPointRelabel_one, Category.comp_id, Category.id_comp]

theorem isospectralFamilyFiberRelabelMap_comp {r : ℕ} (hr : 0 < r) (A : AffineFamily PlaneVar K r)
    (σ τ : Equiv.Perm (OrderedLabel.{u} r)) :
    isospectralFamilyFiberRelabelMap K hr A σ ≫ isospectralFamilyFiberRelabelMap K hr A τ =
      isospectralFamilyFiberRelabelMap K hr A (σ * τ) := by
  apply isospectralFamilyFiber_hom_ext K hr A
  · rw [Category.assoc, isospectralFamilyFiberRelabelMap_toField, isospectralFamilyFiberRelabelMap_toField,
      isospectralFamilyFiberRelabelMap_toField]
  · rw [Category.assoc, isospectralFamilyFiberRelabelMap_toOrdered K hr A τ,
      ← Category.assoc, isospectralFamilyFiberRelabelMap_toOrdered K hr A σ,
      Category.assoc, ← orderedPointRelabel_mul,
      isospectralFamilyFiberRelabelMap_toOrdered K hr A (σ * τ)]

/-- The relabelling of a fixed Hilbert fibre is a scheme isomorphism. -/
def isospectralFamilyFiberRelabelIso {r : ℕ} (hr : 0 < r) (A : AffineFamily PlaneVar K r)
    (σ : Equiv.Perm (OrderedLabel.{u} r)) : isospectralFamilyFiber K hr A ≅ isospectralFamilyFiber K hr A where
  hom := isospectralFamilyFiberRelabelMap K hr A σ
  inv := isospectralFamilyFiberRelabelMap K hr A σ⁻¹
  hom_inv_id := by rw [isospectralFamilyFiberRelabelMap_comp, mul_inv_cancel, isospectralFamilyFiberRelabelMap_one]
  inv_hom_id := by rw [isospectralFamilyFiberRelabelMap_comp, inv_mul_cancel, isospectralFamilyFiberRelabelMap_one]

variable {n m : ℕ}
variable (σ : Equiv.Perm (OrderedLabel.{u} (n + m)))
variable (σ₁ : Equiv.Perm (OrderedLabel.{u} n)) (σ₂ : Equiv.Perm (OrderedLabel.{u} m))
variable (h₁ : ∀ i : OrderedLabel.{u} n, σ ⟨Fin.castAdd m i.down⟩ = ⟨Fin.castAdd m (σ₁ i).down⟩)
variable (h₂ : ∀ j : OrderedLabel.{u} m, σ ⟨Fin.natAdd n j.down⟩ = ⟨Fin.natAdd n (σ₂ j).down⟩)

omit [Algebra ℚ K] in
private theorem relabel_comp_select {r s : ℕ} (j : OrderedLabel.{u} r → OrderedLabel.{u} s)
    (τ : Equiv.Perm (OrderedLabel.{u} s)) (ρ : Equiv.Perm (OrderedLabel.{u} r))
    (hj : ∀ i, τ (j i) = j (ρ i)) :
    orderedPointRelabel K τ ≫ Spec.map (CommRingCat.ofHom
      (rename (R := K) (fun i : OrderedLabel.{u} r × Bool ↦ (j i.1, i.2))).toRingHom) =
    Spec.map (CommRingCat.ofHom (rename (R := K)
      (fun i : OrderedLabel.{u} r × Bool ↦ (j i.1, i.2))).toRingHom) ≫ orderedPointRelabel K ρ := by
  unfold orderedPointRelabel
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply MvPolynomial.ringHom_ext
  · intro x
    simp
  · rintro ⟨i, b⟩
    simp [hj]

omit [Algebra ℚ K] in
include h₁ in
@[reassoc]
theorem orderedPointRelabel_comp_orderedFirstBlockMap :
    orderedPointRelabel K σ ≫ orderedFirstBlockMap K n m =
      orderedFirstBlockMap K n m ≫ orderedPointRelabel K σ₁ :=
  relabel_comp_select K (fun i ↦ ⟨Fin.castAdd m i.down⟩) σ σ₁ h₁

omit [Algebra ℚ K] in
include h₂ in
@[reassoc]
theorem orderedPointRelabel_comp_orderedSecondBlockMap :
    orderedPointRelabel K σ ≫ orderedSecondBlockMap K n m =
      orderedSecondBlockMap K n m ≫ orderedPointRelabel K σ₂ :=
  relabel_comp_select K (fun j ↦ ⟨Fin.natAdd n j.down⟩) σ σ₂ h₂

variable [IsAlgClosed K] (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal)
variable {a b : Plane (R := K)} (ha : a ∈ F.ideal) (hb : b ∈ G.ideal) (hab : a + b = 1)

local notation "f₁" => isospectralFamilyFiberToField K hn F
local notation "f₂" => isospectralFamilyFiberToField K hm G
local notation "A" => F.disjointUnion G hC
local notation "Z" => isospectralUnionFiberSelectorOpen K h F G hC a b
local notation "e" => isospectralFixedUnionFiberBlockIso K hn hm h F G hC ha hb hab

/-- The independent geometric label actions on the two factors of the cut. -/
def familyFiberPairRelabelMap : pullback f₁ f₂ ⟶ pullback f₁ f₂ :=
  pullback.map f₁ f₂ f₁ f₂ (isospectralFamilyFiberRelabelMap K hn F σ₁)
    (isospectralFamilyFiberRelabelMap K hm G σ₂) (𝟙 _) (by
      rw [Category.comp_id, isospectralFamilyFiberRelabelMap_toField]) (by
      rw [Category.comp_id, isospectralFamilyFiberRelabelMap_toField])

include h₁ h₂ in
/-- Independent relabelling of the two fixed fibres agrees with a permutation
of the total fibre which restricts to those permutations on the two blocks. -/
theorem isospectralFixedUnionFiberBlockIso_relabel :
    familyFiberPairRelabelMap K σ₁ σ₂ hn hm F G ≫ (e).hom ≫ (Z).ι =
      (e).hom ≫ (Z).ι ≫ isospectralFamilyFiberRelabelMap K h A σ := by
  apply isospectralFamilyFiber_hom_ext K h A
  · simp only [Category.assoc, isospectralFixedUnionFiberBlockIso_toField,
      isospectralFamilyFiberRelabelMap_toField, familyFiberPairRelabelMap, pullback.map, pullback.lift_fst_assoc,
      isospectralFamilyFiberRelabelMap_toField]
  · apply (cancel_mono (orderedAppendIso K n m).inv).mp
    apply pullback.hom_ext
    · have hProj := isospectralFixedUnionFiberBlockIso_toFirstOrdered K hn hm h F G hC ha hb hab
      simp only [isospectralFamilyFiberToOrderedPoints, Category.assoc] at hProj
      simp only [Category.assoc, orderedAppendIso, orderedBlockSplitMap_fst]
      rw [isospectralFamilyFiberRelabelMap_toOrdered_assoc,
        orderedPointRelabel_comp_orderedFirstBlockMap K σ σ₁ h₁,
        isospectralFixedUnionFiberBlockIso_toFirstOrdered_assoc,
        hProj,
        familyFiberPairRelabelMap, pullback.lift_fst_assoc, Category.assoc,
        isospectralFamilyFiberRelabelMap_toOrdered]
      simp only [isospectralFamilyFiberToOrderedPoints, Category.assoc]
    · have hProj := isospectralFixedUnionFiberBlockIso_toSecondOrdered K hn hm h F G hC ha hb hab
      simp only [isospectralFamilyFiberToOrderedPoints, Category.assoc] at hProj
      simp only [Category.assoc, orderedAppendIso, orderedBlockSplitMap_snd]
      rw [isospectralFamilyFiberRelabelMap_toOrdered_assoc,
        orderedPointRelabel_comp_orderedSecondBlockMap K σ σ₂ h₂,
        isospectralFixedUnionFiberBlockIso_toSecondOrdered_assoc,
        hProj,
        familyFiberPairRelabelMap, pullback.lift_snd_assoc, Category.assoc,
        isospectralFamilyFiberRelabelMap_toOrdered]
      simp only [isospectralFamilyFiberToOrderedPoints, Category.assoc]

end QtSelection.Geometry.MonomialChart.Atlas
