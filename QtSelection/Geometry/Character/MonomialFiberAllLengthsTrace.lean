import QtSelection.Geometry.Character.HaimanCoefficientExtension
import QtSelection.Geometry.Character.MonomialEmptyOrderedFiber

/-!
# Weighted traces on monomial ordered fibres in every length

The same actual coordinate scaling and relabeling act on the empty fibre.
The Haiman character identity in positive length then extends to that unit fibre.
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas QtSelection.Macdonald YoungDiagram

variable (K : Type) [Field K]

/-- The actual label permutation followed by coordinate scaling on the chart fibre. -/
def monomialFiberWeightedAlgHomAllLengths (D : YoungDiagram) (a b : Kˣ)
    (σ : Equiv.Perm (OrderedLabel.{0} D.card)) :
    monomialIsospectralFiberRing K D →ₐ[K] monomialIsospectralFiberRing K D :=
  (monomialIsospectralFiberScale K D a b).comp
    (@orderedChartFiberRelabel K _ D.card (diagramFerrersIndex D) K _ (monomialChartPointAlgebra K D) σ)

/-- The trace of the weighted algebra endomorphism on the chart fibre. -/
def monomialFiberWeightedTraceAllLengths (D : YoungDiagram) (a b : Kˣ)
    (σ : Equiv.Perm (OrderedLabel.{0} D.card)) : K :=
  LinearMap.trace K (monomialIsospectralFiberRing K D)
    (monomialFiberWeightedAlgHomAllLengths K D a b σ).toLinearMap

/-- The actual ordered monomial fibre is finite also in length zero. -/
theorem monomialIsospectralFiberRing_finite_allLengths (D : YoungDiagram) :
    Module.Finite K (monomialIsospectralFiberRing K D) := by
  by_cases hD : 0 < D.card
  · exact monomialIsospectralFiberRing_finite K D hD
  · rw [eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hD)]
    let e := (monomialEmptyOrderedFiberEquiv K).symm.toLinearEquiv
    exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- The native weighted operator on the ground-field fibre is the identity. -/
theorem monomialFiberWeightedAlgHomAllLengths_bot (a b : Kˣ)
    (σ : Equiv.Perm (OrderedLabel.{0} (⊥ : YoungDiagram).card)) :
    monomialFiberWeightedAlgHomAllLengths K ⊥ a b σ = AlgHom.id K _ := by
  let e := (monomialEmptyOrderedFiberEquiv K).symm
  apply AlgHom.ext
  intro x
  obtain ⟨c, rfl⟩ := e.surjective x
  rw [show e c = algebraMap K (monomialIsospectralFiberRing K ⊥) c by
    simpa only [Algebra.algebraMap_self_apply] using e.commutes c]
  exact (monomialFiberWeightedAlgHomAllLengths K ⊥ a b σ).commutes c

@[simp]
theorem monomialFiberWeightedTraceAllLengths_bot (a b : Kˣ)
    (σ : Equiv.Perm (OrderedLabel.{0} (⊥ : YoungDiagram).card)) :
    monomialFiberWeightedTraceAllLengths K ⊥ a b σ = 1 := by
  let _ := monomialIsospectralFiberRing_finite_allLengths K ⊥
  rw [monomialFiberWeightedTraceAllLengths, monomialFiberWeightedAlgHomAllLengths_bot]
  change LinearMap.trace K (monomialIsospectralFiberRing K ⊥) LinearMap.id = 1
  rw [LinearMap.trace_id, (monomialEmptyOrderedFiberEquiv K).toLinearEquiv.finrank_eq,
    Module.finrank_self, Nat.cast_one]

theorem modifiedMacdonaldCoords_degreeCongr {d e N : ℕ} (h : d = e)
    (hd : d ≤ N) (he : e ≤ N) (p r : d.Partition) :
    modifiedMacdonaldCoords he (partitionDegreeCongr h p) (partitionDegreeCongr h r) =
      modifiedMacdonaldCoords hd p r := by
  subst e
  rfl

private theorem toPartition_degreeCongr (D : YoungDiagram) {d : ℕ} (h : d = D.card) :
    partitionDegreeCongr h (D.toPartition h.symm) = D.toPartition rfl := by
  subst d
  rfl

/-- The sole power-sum coordinate of a degree-zero modified Macdonald function is one. -/
theorem modifiedMacdonaldCoords_of_degree_zero {d N : ℕ} (hd : d = 0) (h : d ≤ N)
    (p q : d.Partition) : modifiedMacdonaldCoords h p q = 1 := by
  subst d
  have hn := sum_modifiedMacdonaldCoords_eq_one h p
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _) (fun r _ hr =>
    (hr (Subsingleton.elim r q)).elim)] at hn
  exact hn

/-- The empty cycle partition has centralizer factor one. -/
theorem partitionZ_of_degree_zero {d : ℕ} (hd : d = 0) (p : d.Partition) : partitionZ p = 1 := by
  simp [partitionZ_eq_prod_Icc, hd]

/-- The actual weighted trace is the mapped modified Macdonald class value in all lengths. -/
theorem monomialFiberWeightedTraceAllLengths_eq_mapped_class_of_flat [CharZero K] [Infinite K]
    (D : YoungDiagram) (hFlat : ∀ (hD : 0 < D.card), Flat (isospectralToHilbert K hD))
    (l : QTField →+* K) {N : ℕ} (hN : D.card ≤ N)
    (a b : Kˣ) (ha : (a : K) = l qParameter) (hb : (b : K) = l tParameter⁻¹)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ OrderedLabel.{0} D.card) (d : Fintype.card ι = D.card) (σ : Equiv.Perm ι) :
    monomialFiberWeightedTraceAllLengths K D a b (e.permCongr σ) =
      l ((partitionZ σ.partition : QTField) *
        modifiedMacdonaldCoords (d ▸ hN : Fintype.card ι ≤ N) (D.toPartition d.symm) σ.partition) := by
  by_cases hD : 0 < D.card
  · let _ := hFlat hD
    have hFrob := monomialIsospectralFiberFrobeniusCoordinates_eq_mapped_modifiedMacdonaldCoords_of_flat
      K D hD l hN a b ha hb
    have heq : monomialLabelPartitionEquiv K D (e.permCongr σ).partition =
        partitionDegreeCongr d σ.partition :=
      Nat.Partition.ext (by
        unfold monomialLabelPartitionEquiv
        simpa only [partitionDegreeCongr_parts] using partition_parts_permCongr e σ)
    have hz : partitionZ (e.permCongr σ).partition = partitionZ σ.partition := by
      simpa only [partitionDegreeCongr_partitionZ, monomialLabelPartitionEquiv] using congrArg partitionZ heq
    have htrace : monomialFiberWeightedTraceAllLengths K D a b (e.permCongr σ) =
        (partitionZ (e.permCongr σ).partition : K) *
          monomialIsospectralFiberFrobeniusCoordinates K D hD (a : K) (b : K)
            (monomialLabelPartitionEquiv K D (e.permCongr σ).partition) := by
      rw [monomialIsospectralFiberFrobeniusCoordinates_partition, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (partitionZ_pos _).ne'), one_mul]
      rfl
    rw [htrace, hFrob, heq, hz, map_mul, map_natCast]
    dsimp only
    rw [← toPartition_degreeCongr D d, modifiedMacdonaldCoords_degreeCongr]
  · have hD0 : D.card = 0 := Nat.eq_zero_of_not_pos hD
    have hi0 : Fintype.card ι = 0 := d.trans hD0
    rw [modifiedMacdonaldCoords_of_degree_zero hi0, partitionZ_of_degree_zero hi0,
      Nat.cast_one, one_mul, map_one]
    have hBot := eq_bot_of_card_eq_zero hD0
    subst D
    exact monomialFiberWeightedTraceAllLengths_bot K a b _

end QtSelection.Geometry.Character
