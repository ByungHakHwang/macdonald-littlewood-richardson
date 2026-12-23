import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedFlatDepth
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Dimension
import QtSelection.Geometry.Punctual.DimensionTrdeg

/-!
# Compatible affine charts of the finite ordered nested projection
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
variable (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))

local notation "Y" => orderedNestedFirstScheme K k
local notation "a" => orderedNestedFirstToNested K k
local notation "R" => nestedChartRing K D E
local notation "j" => nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))

/-- The inverse image of a nested Ferrers chart in the actual ordered incidence. -/
abbrev orderedNestedCompatibleChart : Scheme.{u} := pullback j a

local notation "U" => orderedNestedCompatibleChart K k D E

instance orderedNestedCompatibleChart_isAffine : IsAffine U := by
  change IsAffine (pullback j a)
  exact isAffine_of_isAffineHom (pullback.fst j a)

/-- The affine coordinate ring of a pulled-back nested Ferrers chart. -/
abbrev orderedNestedCompatibleChartRing : Type u := Γ(U, ⊤)

local notation "A" => orderedNestedCompatibleChartRing K k D E

/-- The chosen affine open immersion into the actual ordered nested scheme. -/
def orderedNestedCompatibleChartInclusion : Spec (CommRingCat.of A) ⟶ Y :=
  (U).isoSpec.inv ≫ pullback.snd j a

instance orderedNestedCompatibleChartInclusion_isOpenImmersion :
    IsOpenImmersion (orderedNestedCompatibleChartInclusion K k D E) := by
  unfold orderedNestedCompatibleChartInclusion
  infer_instance

private def orderedNestedCompatibleChartProjection : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) :=
  (U).isoSpec.inv ≫ pullback.fst j a

local notation "p" => orderedNestedCompatibleChartProjection K k D E

instance orderedNestedCompatibleChartRing_algebra : Algebra R A :=
  (Spec.preimage p).hom.toAlgebra

instance orderedNestedCompatibleChartRing_finite : Module.Finite R A := by
  have h : IsFinite p := by
    unfold orderedNestedCompatibleChartProjection
    infer_instance
  have hp : Spec.map (CommRingCat.ofHom (algebraMap R A)) = p := Spec.map_preimage _
  exact RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp (hp.symm ▸ h))

instance orderedNestedCompatibleChartRing_flat [Flat a] : Module.Flat R A := by
  have h : Flat p := by
    unfold orderedNestedCompatibleChartProjection
    infer_instance
  have hp : Spec.map (CommRingCat.ofHom (algebraMap R A)) = p := Spec.map_preimage _
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mp (hp.symm ▸ h)

instance orderedNestedCompatibleChartRing_baseAlgebra : Algebra K A :=
  ((algebraMap R A).comp (algebraMap K R)).toAlgebra

instance orderedNestedCompatibleChartRing_scalarTower : IsScalarTower K R A :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance orderedNestedCompatibleChartRing_finiteType :
    Algebra.FiniteType K A := by
  have : Algebra.FiniteType K R := Algebra.FiniteType.of_finitePresentation
  exact Algebra.FiniteType.trans (S := R) inferInstance inferInstance

private theorem under_mem_minimalPrimes_of_flat {C B : Type u} [CommRing C] [CommRing B]
    [Algebra C B] [Module.Flat C B] (q : Ideal B) (hq : q ∈ minimalPrimes B) :
    q.under C ∈ minimalPrimes C := by
  have : q.IsPrime := hq.isPrime
  refine ⟨⟨Ideal.IsPrime.comap _, bot_le⟩, ?_⟩
  intro r hr hle
  have : r.IsPrime := hr.1
  have hLift : ∃ t : Ideal B, t ≤ q ∧ t.IsPrime ∧ t.LiesOver r :=
    Ideal.exists_ideal_le_liesOver_of_le q hle
  obtain ⟨t, ht, htp, htr⟩ := hLift
  have hqt := hq.2 ⟨htp, bot_le⟩ ht
  have hEq : t = q := le_antisymm ht hqt
  subst t
  exact (Ideal.over_def q r).ge

/-- In a flat integral extension, an irreducible component has the dimension
of the component below it. -/
private theorem ringKrullDim_quotient_of_flat_integral {C B : Type u} [CommRing C] [CommRing B]
    [Algebra C B] [Module.Flat C B] [Algebra.IsIntegral C B] {d : WithBot ℕ∞}
    (h : ∀ x : PrimeSpectrum C, x.asIdeal ∈ minimalPrimes C → (Order.coheight x : WithBot ℕ∞) = d)
    (q : Ideal B) (hq : q ∈ minimalPrimes B) : ringKrullDim (B ⧸ q) = d := by
  have : q.IsPrime := hq.isPrime
  let t := q.under C
  have hMinimal : t ∈ minimalPrimes C := under_mem_minimalPrimes_of_flat q hq
  have ht : t.IsPrime := hMinimal.isPrime
  let : FaithfulSMul (C ⧸ t) (B ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective (C ⧸ t) (B ⧸ q)).mpr Ideal.quotientMap_injective
  rw [Punctual.ringKrullDim_eq_of_integral_algebra (C ⧸ t) (B ⧸ q)]
  exact (Punctual.ringKrullDim_prime_quotient_eq_coheight ⟨t, ht⟩).trans (h ⟨t, ht⟩ hMinimal)

/-- Flatness over the ordinary compatible Ferrers chart gives the expected
dimension for every irreducible component of its actual ordered preimage. -/
theorem orderedNestedCompatibleChartRing_component_dim [Flat a]
    (hDE : D.down.val.cells ⊆ E.down.val.cells) (q : Ideal A) (hq : q ∈ minimalPrimes A) :
    ringKrullDim (A ⧸ q) = ((2 * ((k + 1) + 1) : ℕ) : WithBot ℕ∞) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  exact ringKrullDim_quotient_of_flat_integral (C := R)
    (nestedChart_coheight_of_minimal K (Nat.succ_pos k) D E hDE) q hq

omit D E in
/-- The ordered pullbacks of compatible Ferrers charts cover the actual
ordered nested scheme. -/
theorem exists_orderedNestedCompatibleChart_at (y : Y) :
    ∃ (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1)),
      D.down.val.cells ⊆ E.down.val.cells ∧
      y ∈ Set.range (orderedNestedCompatibleChartInclusion K k D E) := by
  obtain ⟨D, E, _, hDE, _, x, hx⟩ := exists_compatibleNestedChart_at K (Nat.succ_pos k) (a y)
  obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))) a) x y hx
  let e := (orderedNestedCompatibleChart K k D E).isoSpec
  let t : orderedNestedCompatibleChart K k D E ⟶ Y := pullback.snd
    (nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))) a
  refine ⟨D, E, hDE, e.hom z, ?_⟩
  have hz' : e.inv (e.hom z) = z := by
    rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  change t (e.inv (e.hom z)) = _
  rwa [hz']

end QtSelection.Geometry.MonomialChart.Atlas
