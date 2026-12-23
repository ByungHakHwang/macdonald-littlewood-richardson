import QtSelection.Geometry.Character.MonomialFiberAllLengthsTrace

/-!
# The signed exterior trace with zero lengths

The actual ordered-fibre traces and coordinate-difference exterior trace
give the sign-weighted average for arbitrary monomial diagrams.
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas QtSelection.Macdonald YoungDiagram

variable (K : Type) [Field K]

private theorem map_prod_cycleWeights (l : QTField →+* K) (p : Multiset ℕ) :
    l (p.map (koszulCycleWeight qParameter tParameter)).prod =
      (p.map (koszulCycleWeight (l qParameter) (l tParameter))).prod := by
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun r _ ↦ by simp [koszulCycleWeight]

variable (D E L : YoungDiagram)

private abbrev traceLabels (n : ℕ) : Type := OrderedLabel n

local notation "A" => traceLabels D.card
local notation "B" => traceLabels E.card
local notation "C" => traceLabels L.card

/-- The Young-subgroup average of the three actual fibre traces and the
sign-weighted alternating exterior trace on the coordinate differences. -/
def monomialTripleSignExteriorTraceAllLengths (e : A ⊕ B ≃ C) (a b : Kˣ) : K :=
  (((Fintype.card A).factorial : K) * ((Fintype.card B).factorial : K))⁻¹ *
    ∑ σ : Equiv.Perm A, ∑ τ : Equiv.Perm B,
      let p := Equiv.Perm.sumCongr σ τ
      monomialFiberWeightedTraceAllLengths K D a b σ *
        monomialFiberWeightedTraceAllLengths K E a b τ *
        monomialFiberWeightedTraceAllLengths K L a b (e.permCongr p) *
        (↑(permutationSign (k := K) (MonoidHom.id (Equiv.Perm (A ⊕ B))) p) : K) *
        (∑ r ∈ Finset.range (Fintype.card ((A ⊕ B) ⊕ (A ⊕ B)) + 1),
          (-1 : K) ^ r * LinearMap.trace K (⋀[K]^r ((A ⊕ B) ⊕ (A ⊕ B) → K))
            (exteriorPower.map r (permutationCoordinateMap p (a : K) (b : K))))

/-- The actual signed exterior average is the hook-normalized Macdonald
coefficient for all lengths, including empty diagrams. -/
theorem monomialTripleSignExteriorTraceAllLengths_eq_mapped_structureCoeff_of_flat [CharZero K] [Infinite K]
    (e : A ⊕ B ≃ C) (l : QTField →+* K) (hLSize : L.card = D.card + E.card)
    (a b : Kˣ) (ha : (a : K) = l qParameter) (hb : (b : K) = l tParameter⁻¹)
    (hFlatD : ∀ hd : 0 < D.card, Flat (isospectralToHilbert K hd))
    (hFlatE : ∀ hd : 0 < E.card, Flat (isospectralToHilbert K hd))
    (hFlatL : ∀ hd : 0 < L.card, Flat (isospectralToHilbert K hd)) :
    monomialTripleSignExteriorTraceAllLengths K D E L e a b =
      l ((-1 : QTField) ^ (D.card + E.card) *
        (tParameter⁻¹) ^ (D.card + E.card + diagramNStatistic D +
          diagramNStatistic E + diagramNStatistic L) *
        diagramLowerProduct D * diagramLowerProduct E * diagramUpperProduct L *
        stableStructureCoeff D E L) := by
  classical
  let N := D.card + E.card
  have hN : D.card + E.card ≤ N := le_rfl
  let d : Fintype.card A = D.card := by simp
  let f : Fintype.card B = E.card := by simp
  let g : Fintype.card A + Fintype.card B = L.card :=
    (congrArg₂ (· + ·) d f).trans hLSize.symm
  let eSum := Fintype.card_sum (α := A) (β := B)
  have hN' : Fintype.card A + Fintype.card B ≤ N := by simpa [d, f] using hN
  have hND : Fintype.card A ≤ N := by omega
  have hNE : Fintype.card B ≤ N := by omega
  let pD := D.toPartition d.symm
  let pE := E.toPartition f.symm
  let pL := L.toPartition g.symm
  let χD (r : (Fintype.card A).Partition) :=
    (partitionZ r : QTField) * modifiedMacdonaldCoords hND pD r
  let χE (r : (Fintype.card B).Partition) :=
    (partitionZ r : QTField) * modifiedMacdonaldCoords hNE pE r
  let χL (r : (Fintype.card (A ⊕ B)).Partition) :=
    (partitionZ r : QTField) * modifiedMacdonaldCoords hN' pL (partitionDegreeCongr eSum r)
  have hZ {k : ℕ} (r : k.Partition) : (partitionZ r : QTField) ≠ 0 :=
    Nat.cast_ne_zero.mpr (partitionZ_pos r).ne'
  have hχD : frobeniusCoefficients χD = modifiedMacdonaldCoords hND pD := by
    funext r
    exact inv_mul_cancel_left₀ (hZ r) _
  have hχE : frobeniusCoefficients χE = modifiedMacdonaldCoords hNE pE := by
    funext r
    exact inv_mul_cancel_left₀ (hZ r) _
  have hχL : frobeniusCoefficients χL =
      fun r ↦ modifiedMacdonaldCoords hN' pL (partitionDegreeCongr eSum r) := by
    funext r
    exact inv_mul_cancel_left₀ (hZ r) _
  have h := congrArg l
    (weightedBlockAverage_modifiedMacdonald_eq_structureCoeff hN' pD pE pL χD χE χL hχD hχE hχL)
  simp only [pD, pE, pL, ofPartition_toPartition, d, f] at h
  rw [← h]
  simp only [monomialTripleSignExteriorTraceAllLengths, d, f, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  let p := Equiv.Perm.sumCongr σ τ
  change monomialFiberWeightedTraceAllLengths K D a b σ * monomialFiberWeightedTraceAllLengths K E a b τ *
    monomialFiberWeightedTraceAllLengths K L a b (e.permCongr p) * _ * _ = _
  have hTraceD : monomialFiberWeightedTraceAllLengths K D a b σ = l (χD σ.partition) := by
    simpa only [show (Equiv.refl A).permCongr σ = σ by ext; rfl] using
      monomialFiberWeightedTraceAllLengths_eq_mapped_class_of_flat K D hFlatD l
        (by omega : D.card ≤ N) a b ha hb (Equiv.refl A) d σ
  have hTraceE : monomialFiberWeightedTraceAllLengths K E a b τ = l (χE τ.partition) := by
    simpa only [show (Equiv.refl B).permCongr τ = τ by ext; rfl] using
      monomialFiberWeightedTraceAllLengths_eq_mapped_class_of_flat K E hFlatE l
        (by omega : E.card ≤ N) a b ha hb (Equiv.refl B) f τ
  have hTraceL : monomialFiberWeightedTraceAllLengths K L a b (e.permCongr p) = l (χL p.partition) := by
    have h' := monomialFiberWeightedTraceAllLengths_eq_mapped_class_of_flat K L hFlatL l
      (by omega : L.card ≤ N) a b ha hb e (eSum.trans g) p
    have hpL : partitionDegreeCongr eSum (L.toPartition (eSum.trans g).symm) = pL :=
      Nat.Partition.ext (by rw [partitionDegreeCongr_parts]; rfl)
    change _ = l ((partitionZ p.partition : QTField) *
      modifiedMacdonaldCoords hN' pL (partitionDegreeCongr eSum p.partition))
    rw [h', ← hpL, modifiedMacdonaldCoords_degreeCongr]
  rw [hTraceD, hTraceE, hTraceL, mul_assoc, ha, hb, map_inv₀,
      sign_mul_alternating_exteriorTrace_permutation, ← map_prod_cycleWeights]

end QtSelection.Geometry.Character
