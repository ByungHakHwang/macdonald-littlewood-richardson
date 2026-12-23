import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedIncidenceGeometry
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedBlockPrefix
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedAppendPrefix
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Factorization

/-!
# The product and separated opens in ordered nested block factorization
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n) (k : ℕ)

local notation "r₁" => Nat.succ_pos k
local notation "r₂" => Nat.succ_pos (k + 1)
local notation "h₁" => Nat.add_pos_left hn (k + 1)
local notation "h₂" => Nat.add_pos_left hn (k + 2)
local notation "sml" => orderedNestedFirstToSmall S k
local notation "big" => orderedNestedFirstToLarge S k
local notation "bL" => isospectralToBase S hn
local notation "bR" => (big ≫ isospectralToBase S r₂)

/-- Product of the unaltered ordered block and the smaller ordered flag. -/
abbrev orderedNestedBlockProduct : Scheme.{u} := pullback bL bR

local notation "P" => orderedNestedBlockProduct S hn k

/-- Forget the smaller right member of the product flag. -/
def orderedNestedBlockProductToLargerPair : P ⟶ isospectralPair S hn r₂ :=
  pullback.lift (pullback.fst bL bR) (pullback.snd bL bR ≫ big)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- Forget the larger right member of the product flag. -/
def orderedNestedBlockProductToSmallerPair : P ⟶ isospectralPair S hn r₁ :=
  pullback.lift (pullback.fst bL bR) (pullback.snd bL bR ≫ sml) (pullback.condition.trans
    ((congrArg (pullback.snd bL bR ≫ ·) (orderedNestedFirstToSmall_comp_toBase S k).symm).trans
      (Category.assoc _ _ _).symm))

local notation "toBig" => orderedNestedBlockProductToLargerPair S hn k
local notation "toSmall" => orderedNestedBlockProductToSmallerPair S hn k
local notation "appBig" => isospectralPairAppendedPoints S hn r₂
local notation "appSmall" => isospectralPairAppendedPoints S hn r₁

@[reassoc (attr := simp)]
theorem orderedNestedBlockProductToLargerPair_fst : toBig ≫ pullback.fst _ _ = pullback.fst bL bR :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem orderedNestedBlockProductToLargerPair_snd :
    toBig ≫ pullback.snd _ _ = pullback.snd bL bR ≫ big :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem orderedNestedBlockProductToSmallerPair_fst : toSmall ≫ pullback.fst _ _ = pullback.fst bL bR :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem orderedNestedBlockProductToSmallerPair_snd :
    toSmall ≫ pullback.snd _ _ = pullback.snd bL bR ≫ sml :=
  pullback.lift_snd _ _ _

private theorem orderedNestedBlockProduct_orderPair_prefix :
    toBig ≫ isospectralPairToOrderedPoints S hn r₂ ≫ orderedPairPrefix S n (k + 1) =
      toSmall ≫ isospectralPairToOrderedPoints S hn r₁ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, orderedPairPrefix_fst, isospectralPairToOrderedPoints_fst,
      orderedNestedBlockProductToLargerPair_fst_assoc, orderedNestedBlockProductToSmallerPair_fst_assoc]
  · simp only [Category.assoc, orderedPairPrefix_snd, isospectralPairToOrderedPoints_snd_assoc,
      isospectralPairToOrderedPoints_snd, orderedNestedBlockProductToLargerPair_snd_assoc,
      orderedNestedBlockProductToSmallerPair_snd_assoc]
    exact congrArg (pullback.snd bL bR ≫ ·) (orderedNestedFirstToLarge_prefix S k)

@[reassoc]
theorem orderedNestedBlockProduct_order_prefix :
    toBig ≫ appBig ≫ orderedFirstBlockMap S (n + (k + 1)) 1 = toSmall ≫ appSmall := by
  change toBig ≫ (isospectralPairToOrderedPoints S hn r₂ ≫ orderedAppendMap S n (k + 2)) ≫
      orderedFirstBlockMap S (n + (k + 1)) 1 =
    toSmall ≫ isospectralPairToOrderedPoints S hn r₁ ≫ orderedAppendMap S n (k + 1)
  rw [Category.assoc (isospectralPairToOrderedPoints S hn r₂), orderedAppendMap_comp_prefix,
    ← Category.assoc (isospectralPairToOrderedPoints S hn r₂), ← Category.assoc toBig,
    orderedNestedBlockProduct_orderPair_prefix, Category.assoc]

/-- The product open where the unaltered support is disjoint from the
support of the larger right-hand member. -/
abbrev orderedNestedBlockProductOpen : (P).Opens :=
  (toBig ≫ appBig) ⁻¹ᵁ orderedBlocksSeparatedOpen S n (k + 2)

/-- The corresponding open in the full ordered nested flag. -/
abbrev orderedNestedBlocksSeparatedOpen : (orderedNestedFirstScheme S (n + k)).Opens :=
  (orderedNestedFirstToLarge S (n + k) ≫ isospectralToOrderedPoints S h₂) ⁻¹ᵁ
    orderedBlocksSeparatedOpen S n (k + 2)

local notation "PO" => orderedNestedBlockProductOpen S hn k
local notation "YO" => orderedNestedBlocksSeparatedOpen S hn k

/-- The strictly separated product flag gives a disjoint larger pair. -/
def orderedNestedBlockProductOpenToLargerPair :
    (PO : Scheme) ⟶ (isospectralPairDisjointOpen S hn r₂ : Scheme) :=
  IsOpenImmersion.lift (isospectralPairDisjointOpen S hn r₂).ι ((PO).ι ≫ toBig) (by
    rw [Scheme.Opens.range_ι, isospectralPairDisjointOpen_eq_orderedPreimage]
    rintro _ ⟨x, rfl⟩
    exact x.property)

/-- The strictly separated product flag also gives a disjoint smaller pair. -/
def orderedNestedBlockProductOpenToSmallerPair :
    (PO : Scheme) ⟶ (isospectralPairDisjointOpen S hn r₁ : Scheme) :=
  IsOpenImmersion.lift (isospectralPairDisjointOpen S hn r₁).ι ((PO).ι ≫ toSmall) (by
    rw [Scheme.Opens.range_ι, isospectralPairDisjointOpen_eq_orderedPreimage]
    rintro _ ⟨x, rfl⟩
    have hx := orderedBlocksSeparatedOpen_le_prefix_preimage S n (k + 1) x.property
    change (toSmall ≫ appSmall) ((PO).ι x) ∈ orderedBlocksSeparatedOpen S n (k + 1)
    rw [← orderedNestedBlockProduct_order_prefix S hn k]
    exact hx)

@[reassoc (attr := simp)]
theorem orderedNestedBlockProductOpenToLargerPair_comp_ι :
    orderedNestedBlockProductOpenToLargerPair S hn k ≫ (isospectralPairDisjointOpen S hn r₂).ι =
      (PO).ι ≫ toBig :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem orderedNestedBlockProductOpenToSmallerPair_comp_ι :
    orderedNestedBlockProductOpenToSmallerPair S hn k ≫ (isospectralPairDisjointOpen S hn r₁).ι =
      (PO).ι ≫ toSmall :=
  IsOpenImmersion.lift_fac _ _ _

/-- The separated full flag induces its smaller ordered point in the
smaller separated open. -/
def orderedNestedBlocksSeparatedToSmallerOpen :
    (YO : Scheme) ⟶ (isospectralBlocksSeparatedOpen S h₁ : Scheme) :=
  IsOpenImmersion.lift (isospectralBlocksSeparatedOpen S h₁).ι
    ((YO).ι ≫ orderedNestedFirstToSmall S (n + k)) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      have hx := orderedBlocksSeparatedOpen_le_prefix_preimage S n (k + 1) x.property
      change (orderedNestedFirstToSmall S (n + k) ≫ isospectralToOrderedPoints S h₁) ((YO).ι x) ∈
        orderedBlocksSeparatedOpen S n (k + 1)
      have h := congrArg
        (fun f : orderedNestedFirstScheme S (n + k) ⟶ orderedPointSpace S (n + (k + 1)) ↦ f ((YO).ι x))
        (orderedNestedFirstToLarge_prefix S (n + k))
      exact h ▸ hx)

/-- The separated full flag induces its larger ordered point. -/
def orderedNestedBlocksSeparatedToLargerOpen :
    (YO : Scheme) ⟶ (isospectralBlocksSeparatedOpen S h₂ : Scheme) :=
  IsOpenImmersion.lift (isospectralBlocksSeparatedOpen S h₂).ι
    ((YO).ι ≫ orderedNestedFirstToLarge S (n + k)) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact x.property)

@[reassoc (attr := simp)]
theorem orderedNestedBlocksSeparatedToSmallerOpen_comp_ι :
    orderedNestedBlocksSeparatedToSmallerOpen S hn k ≫ (isospectralBlocksSeparatedOpen S h₁).ι =
      (YO).ι ≫ orderedNestedFirstToSmall S (n + k) :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem orderedNestedBlocksSeparatedToLargerOpen_comp_ι :
    orderedNestedBlocksSeparatedToLargerOpen S hn k ≫ (isospectralBlocksSeparatedOpen S h₂).ι =
      (YO).ι ≫ orderedNestedFirstToLarge S (n + k) :=
  IsOpenImmersion.lift_fac _ _ _

end QtSelection.Geometry.MonomialChart.Atlas
