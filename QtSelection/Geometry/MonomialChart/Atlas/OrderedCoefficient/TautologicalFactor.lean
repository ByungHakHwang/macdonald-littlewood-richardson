import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalChartAlternation

/-!
# Recovering a labelled tautological factor

If determinant alternation descends to the reduced ordered chart, one can
recover each coordinate of a tautological element by completing it with
basis elements in the other factors, and then applying alternation.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

private theorem det_update_basis_eq_coord {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (i : ι) (x : M) :
    b.det (Function.update b i x) = b.repr x i := by
  have h : b.det.toMultilinearMap.toLinearMap b i = b.coord i := by
    apply b.ext
    intro j
    change b.det (Function.update b i (b j)) = b.repr (b j) i
    by_cases hij : i = j
    · subst j
      rw [Function.update_eq_self, b.det_self, b.repr_self_apply, ite_eq_left rfl]
    · rw [b.repr_self_apply, ite_eq_right (Ne.symm hij)]
      exact b.det.map_eq_zero_of_eq _ (i := i) (j := j) (by
        rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]) hij
  exact DFunLike.congr_fun h x

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "TautRing" => Plane (R := ChartRing) ⧸ orderedChartTautologicalIdeal S D
local notation "ReducedRing" => reducedOrderedChartRing S D
local notation "quotient" => orderedChartTautologicalQuotientAlgHom S D hn
local notation "B" => orderedChartTautologicalBasis S D

/-- Evaluate a tautological element at a fixed label in the reduced ordered chart. -/
def reducedOrderedChartLabelMap (i : (OrderedLabel.{u} n)) : TautRing →ₐ[ChartRing] ReducedRing :=
  (quotient).comp (orderedChartLabelledInclusion S D i)

@[simp]
theorem reducedOrderedChartRelabel_comp_labelMap (σ : Equiv.Perm (OrderedLabel.{u} n)) (i : (OrderedLabel.{u} n)) :
    (reducedOrderedChartRelabel S D σ).comp (reducedOrderedChartLabelMap S D hn i) =
      reducedOrderedChartLabelMap S D hn (σ i) := by
  unfold reducedOrderedChartLabelMap
  rw [← AlgHom.comp_assoc, ← orderedChartTautologicalQuotientAlgHom_comp_relabel,
    AlgHom.comp_assoc, orderedChartLabelledRelabel_comp_inclusion]

/-- The product of the Ferrers basis elements in every label except the given label. -/
def reducedOrderedChartLabelComplement (i : (OrderedLabel.{u} n)) : ReducedRing :=
  ∏ j ∈ Finset.univ.erase i, reducedOrderedChartLabelMap S D hn j (B j)

/-- The alternating functional recovers the matching coefficient after multiplying by the
basis elements in all the other labels. -/
theorem reducedOrderedChart_alternate_mul_labelComplement
    (alt : ReducedRing →ₗ[ChartRing] ChartRing)
    (hAlt : alt.comp (quotient).toLinearMap = orderedChartAlternate S D) (i : (OrderedLabel.{u} n)) (x : TautRing) :
    alt (reducedOrderedChartLabelComplement S D hn i * reducedOrderedChartLabelMap S D hn i x) =
      (B).repr x i := by
  let a : (OrderedLabel.{u} n) → TautRing := Function.update B i x
  have hprod : reducedOrderedChartLabelComplement S D hn i * reducedOrderedChartLabelMap S D hn i x =
      quotient (∏ j, orderedChartLabelledInclusion S D j (a j)) := by
    rw [map_prod]
    change _ = ∏ j, reducedOrderedChartLabelMap S D hn j (a j)
    rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ reducedOrderedChartLabelMap S D hn j (a j))
      (Finset.mem_univ i)]
    change (∏ j ∈ Finset.univ.erase i, reducedOrderedChartLabelMap S D hn j (B j)) *
          reducedOrderedChartLabelMap S D hn i x = _
    rw [show a i = x from Function.update_self i x B]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [show a j = B j from Function.update_of_ne (Finset.ne_of_mem_erase hj) x B]
  calc
    _ = alt (quotient (∏ j, orderedChartLabelledInclusion S D j (a j))) := congrArg alt hprod
    _ = orderedChartAlternate S D (∏ j, orderedChartLabelledInclusion S D j (a j)) :=
      DFunLike.congr_fun hAlt _
    _ = (B).det a := orderedChartAlternate_product S D a
    _ = _ := det_update_basis_eq_coord B i x

/-- The labelled tautological map splits as a linear map when alternation descends. -/
theorem reducedOrderedChart_labelMap_split
    (alt : ReducedRing →ₗ[ChartRing] ChartRing)
    (hAlt : alt.comp (quotient).toLinearMap = orderedChartAlternate S D) (i : (OrderedLabel.{u} n)) :
    ∃ s : ReducedRing →ₗ[ChartRing] TautRing,
      Function.LeftInverse s (reducedOrderedChartLabelMap S D hn i) := by
  let coefficient (j : (OrderedLabel.{u} n)) : ReducedRing →ₗ[ChartRing] ChartRing :=
    alt.comp ((LinearMap.mul ChartRing ReducedRing (reducedOrderedChartLabelComplement S D hn j)).comp
      (reducedOrderedChartRelabel S D (Equiv.swap i j)).toLinearMap)
  let s : ReducedRing →ₗ[ChartRing] TautRing := ∑ j, (coefficient j).smulRight (B j)
  refine ⟨s, fun x ↦ ?_⟩
  have hCoeff (j : (OrderedLabel.{u} n)) : coefficient j (reducedOrderedChartLabelMap S D hn i x) = (B).repr x j := by
    have he := DFunLike.congr_fun (reducedOrderedChartRelabel_comp_labelMap S D hn (Equiv.swap i j) i) x
    change reducedOrderedChartRelabel S D (Equiv.swap i j) (reducedOrderedChartLabelMap S D hn i x) =
      reducedOrderedChartLabelMap S D hn (Equiv.swap i j i) x at he
    rw [Equiv.swap_apply_left] at he
    change alt (reducedOrderedChartLabelComplement S D hn j *
      reducedOrderedChartRelabel S D (Equiv.swap i j) (reducedOrderedChartLabelMap S D hn i x)) = _
    rw [he]
    exact reducedOrderedChart_alternate_mul_labelComplement S D hn alt hAlt j x
  calc
    _ = ∑ j, coefficient j (reducedOrderedChartLabelMap S D hn i x) • B j :=
      LinearMap.sum_apply _ _ _
    _ = ∑ j, (B).repr x j • B j := Finset.sum_congr rfl (fun j _ ↦ congrArg (· • B j) (hCoeff j))
    _ = x := (B).sum_repr x

/-- Scalar faithfulness of the evaluation determinant implies all labelled tautological maps
are split injections on the reduced ordered chart. -/
theorem reducedOrderedChart_labelMap_split_of_faithful
    (hV : Function.Injective (fun r : ChartRing ↦ r • reducedOrderedChartVandermonde S D hn)) (i : (OrderedLabel.{u} n)) :
    ∃ s : ReducedRing →ₗ[ChartRing] TautRing,
      Function.LeftInverse s (reducedOrderedChartLabelMap S D hn i) := by
  obtain ⟨alt, hAlt⟩ := reducedOrderedChart_alternate_descends S D hn hV
  exact reducedOrderedChart_labelMap_split S D hn alt hAlt i

end QtSelection.Geometry.MonomialChart.Atlas
