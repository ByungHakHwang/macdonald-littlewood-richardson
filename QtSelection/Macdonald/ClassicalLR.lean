import QtSelection.Macdonald
import QtSelection.LR.Schur

/-!
# The Littlewood–Richardson value of the Macdonald structure coefficient

Partition vectors give the indices of the full symmetric-polynomial basis.
The finite Schur multiplication theorem identifies its coordinates with the
tableau count, including when the output has the wrong degree.
-/

open scoped Polynomial
open MvPolynomial YoungDiagram TauCeti
open PartitionDivision.Macdonald

namespace QtSelection.Macdonald

noncomputable section

/-- Read the first (N) rows of a diagram as a partition vector. -/
private def vectorOfDiagram (N : ℕ) (D : YoungDiagram) : Nat.PartitionVector N :=
  ⟨fun i => D.rowLen i, fun i j hij => D.rowLen_anti (i : ℕ) (j : ℕ) (Fin.val_le_of_le hij)⟩

private theorem youngDiagram_vectorOfDiagram {N : ℕ} {D : YoungDiagram}
    (h : D.colLen 0 ≤ N) : youngDiagram (vectorOfDiagram N D) = D := by
  apply YoungDiagram.rowLen_injective
  funext i
  by_cases hi : i < N
  · exact rowLen_youngDiagram (vectorOfDiagram N D) (⟨i, hi⟩ : Fin N)
  · have hi' := not_lt.mp hi
    have h1 := YoungDiagram.rowLen_eq_zero_iff.mpr
      ((colLen_zero_youngDiagram_le (vectorOfDiagram N D)).trans hi')
    rw [h1, YoungDiagram.rowLen_eq_zero_iff.mpr (h.trans hi')]

private theorem vectorOfDiagram_youngDiagram {N : ℕ} (a : Nat.PartitionVector N) :
    vectorOfDiagram N (youngDiagram a) = a := by
  apply Subtype.ext
  funext i
  exact rowLen_youngDiagram a i

/-- The full finite-variable Schur basis coordinate equals the Littlewood–Richardson count. -/
theorem schurStructureCoeff_eq_lrCoefficient {N : ℕ}
    (lam mu nu : Nat.PartitionVector N) :
    schurStructureCoeff lam mu nu =
      (LR.coefficient (youngDiagram lam) (youngDiagram mu) (youngDiagram nu) : ℚ) := by
  classical
  let I := {p : ((youngDiagram lam).card + (youngDiagram mu).card).Partition //
    (ofPartition p).colLen 0 ≤ N}
  let e (i : I) := vectorOfDiagram N (ofPartition i.1)
  let c (i : I) := LR.coefficient (youngDiagram lam) (youngDiagram mu) (ofPartition i.1)
  let b := schurBasis N ℚ
  have heq (i : I) : e i = nu ↔ ofPartition i.1 = youngDiagram nu := by
    constructor
    · intro h
      exact (youngDiagram_vectorOfDiagram i.2).symm.trans (congrArg youngDiagram h)
    · intro h
      exact (congrArg (vectorOfDiagram N) h).trans (vectorOfDiagram_youngDiagram nu)
  have hdgm (i : I) : youngDiagram (e i) = ofPartition i.1 :=
    youngDiagram_vectorOfDiagram i.2
  have hprod : b lam * b mu = ∑ i : I, c i • b (e i) := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul,
      b, coe_schurBasis, schurVec, hdgm, c]
    exact LR.diagramSchurPoly_mul_eq_sum _ _
  change b.repr (b lam * b mu) nu = _
  rw [hprod, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [map_nsmul, Module.Basis.repr_self, Finsupp.nsmul_apply, Finsupp.single_apply, heq]
  by_cases hd : (youngDiagram nu).card = (youngDiagram lam).card + (youngDiagram mu).card
  · let i : I := ⟨(youngDiagram nu).toPartition hd, by
      rw [ofPartition_toPartition]
      exact colLen_zero_youngDiagram_le nu⟩
    have hi : ofPartition i.1 = youngDiagram nu := ofPartition_toPartition hd
    rw [Finset.sum_eq_single i]
    · simp [hi, c, nsmul_eq_mul]
    · intro j _ hj
      have hj' : ofPartition j.1 ≠ youngDiagram nu :=
        fun h => hj (Subtype.ext (ofPartition_injective (h.trans hi.symm)))
      simp [hj']
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [LR.coefficient_eq_zero_of_card_ne hd, Nat.cast_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : ofPartition i.1 ≠ youngDiagram nu := fun h =>
      hd ((congrArg YoungDiagram.card h).symm.trans (card_ofPartition _))
    simp [hi]

attribute [local instance] RingHom.ker_isPrime

/-- The generic Macdonald structure coefficient is regular along the diagonal and at the
origin, with the corresponding Littlewood–Richardson coefficient as value at both. -/
theorem structureCoeff_regular_with_lrCoefficient {N : ℕ}
    (lam mu nu : Nat.PartitionVector N) :
    ∃ o : Localization.AtPrime (RingHom.ker originSpecialization), ∃ d : DiagonalLocalRing,
      algebraMap _ CoefficientField o = structureCoeff lam mu nu ∧
      algebraMap _ CoefficientField d = structureCoeff lam mu nu ∧
      specializationHom originSpecialization o =
        (LR.coefficient (youngDiagram lam) (youngDiagram mu) (youngDiagram nu) : ℚ) ∧
      specializationHom diagonalSpecialization d =
        (LR.coefficient (youngDiagram lam) (youngDiagram mu) (youngDiagram nu) :
          FractionRing ℚ[X]) := by
  simpa only [schurStructureCoeff_eq_lrCoefficient, map_natCast] using
    structureCoeff_regular_origin_and_diagonal lam mu nu


/-- A positive Littlewood–Richardson coefficient forces the generic Macdonald coefficient
to be nonzero, since its value at the origin is already nonzero. -/
theorem structureCoeff_ne_zero_of_lrCoefficient_pos {N : ℕ}
    (lam mu nu : Nat.PartitionVector N)
    (h : 0 < LR.coefficient (youngDiagram lam) (youngDiagram mu) (youngDiagram nu)) :
    structureCoeff lam mu nu ≠ 0 := by
  obtain ⟨o, _, ho, _, hvalue, _⟩ := structureCoeff_regular_with_lrCoefficient lam mu nu
  intro hz
  have ho0 : o = 0 := algebraMap_localization_fractionRing_injective originSpecialization (by
    rw [ho, hz, map_zero])
  have hcast : (LR.coefficient (youngDiagram lam) (youngDiagram mu) (youngDiagram nu) : ℚ) = 0 := by
    simpa [ho0] using hvalue.symm
  exact (Nat.ne_of_gt h) (Nat.cast_eq_zero.mp hcast)

end

end QtSelection.Macdonald
