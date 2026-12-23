import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedDisjointLengthOne
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTripleLowerDimension

/-!
# Distinct ordered configurations on the nested incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)

local notation "h" => Nat.succ_pos (k + 1)
local notation "Y" => orderedNestedFirstScheme K k
local notation "C" => (orderedDistinctOpen K (k + 2) : Scheme)
local notation "d" => Scheme.Opens.ι (orderedDistinctOpen K (k + 2))
local notation "big" => orderedNestedFirstToLarge K k
local notation "U" => orderedNestedLengthOneSeparatedOpen K k
local notation "V" => isospectralBlocksSeparatedOpen (n := k + 1) (m := 1) K h
local notation "W" => isospectralDistinctOpen K h
local notation "e" => isospectralDistinctIso K h
local notation "g" => orderedNestedDisjointLengthOneToLargeIso K k
local notation "ord" => isospectralToOrderedPoints K h

omit [IsAlgClosed K] in
private theorem distinctOrdinaryIntoSeparated_range :
    Set.range ((e).inv ≫ (W).ι) ⊆ Set.range (V).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  change ((e).inv ≫ (W).ι ≫ ord) x ∈ orderedBlocksSeparatedOpen K (k + 1) 1
  rw [← isospectralDistinctToOrdered_comp_ι K h, ← Category.assoc, ← isospectralDistinctIso_hom,
    Iso.inv_hom_id, Category.id_comp]
  exact orderedDistinctOpen_le_orderedBlocksSeparatedOpen K (k + 1) 1 x.property

private def distinctOrdinaryIntoSeparated : C ⟶ (V : Scheme) :=
  IsOpenImmersion.lift (V).ι ((e).inv ≫ (W).ι) (distinctOrdinaryIntoSeparated_range K k)

omit [IsAlgClosed K] in
@[reassoc]
private theorem distinctOrdinaryIntoSeparated_comp_ι :
    distinctOrdinaryIntoSeparated K k ≫ (V).ι = (e).inv ≫ (W).ι :=
  IsOpenImmersion.lift_fac _ _ _

/-- A distinct ordered configuration gives the nested flag obtained by
removing its last point. -/
def orderedNestedDistinctSection : C ⟶ Y :=
  distinctOrdinaryIntoSeparated K k ≫ (g).inv ≫ (U).ι

@[reassoc]
theorem orderedNestedDistinctSection_toLarge :
    orderedNestedDistinctSection K k ≫ big = (e).inv ≫ (W).ι := by
  rw [orderedNestedDistinctSection, Category.assoc, Category.assoc,
    ← orderedNestedDisjointLengthOneToLargeIso_comp_ι K k, Iso.inv_hom_id_assoc,
    distinctOrdinaryIntoSeparated_comp_ι]

@[reassoc]
theorem orderedNestedDistinctSection_fullOrder :
    orderedNestedDistinctSection K k ≫ orderedNestedFirstFullOrder K k = d := by
  rw [← orderedNestedFirstToLarge_toOrdered K k, orderedNestedDistinctSection_toLarge_assoc,
    ← isospectralDistinctToOrdered_comp_ι K h, ← isospectralDistinctIso_hom,
    Iso.inv_hom_id_assoc]

end QtSelection.Geometry.MonomialChart.Atlas
