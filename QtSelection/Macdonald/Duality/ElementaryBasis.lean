import QtSelection.Macdonald.Duality.ConjugateIndex
import QtSelection.Macdonald.Duality.ElementaryTriangular

/-!
# Elementary products in the stable monomial basis

The monomial coefficient of conjugate shape is one. All coefficients at
partitions outside the weak lower dominance ideal of that shape vanish.
-/

namespace QtSelection.Macdonald

open MvPolynomial PartitionDivision.Macdonald

variable {N d : ℕ} {K : Type*} [CommSemiring K] [Nontrivial K]

private theorem elementaryExponent_parts_eq (p : d.Partition) :
    elementaryExponent N p.parts = partitionVectorFinsupp (partitionIndex N p.conjugate) := by
  ext i
  rw [elementaryExponent_apply, partitionVectorFinsupp_apply, partitionIndex_conjugate_apply]

/-- The elementary product indexed by `p` is monic at the conjugate exponent. -/
theorem coeff_esymmPart_conjugate (h : d ≤ N) (p : d.Partition) :
    (esymmPart (Fin N) K p).coeff (partitionVectorFinsupp (partitionIndex N p.conjugate)) = 1 := by
  rw [← elementaryExponent_parts_eq, esymmPart]
  exact coeff_elementaryProduct_leading p.parts (fun r hr ↦ (p.le_of_mem_parts hr).trans h)

/-- An elementary product has no monomial indexed outside the dominance ideal
of the conjugate partition. -/
theorem coeff_esymmPart_eq_zero_of_not_dominates (h : d ≤ N) (p q : d.Partition)
    (hdom : ¬ TauCeti.Dominates p.conjugate q) :
    (esymmPart (Fin N) K p).coeff (partitionVectorFinsupp (partitionIndex N q)) = 0 := by
  by_contra hne
  apply hdom
  have hmem := MvPolynomial.mem_support_iff.mpr hne
  rw [TauCeti.dominates_iff]
  intro k
  rw [← prefixSize_partitionIndex h q, ← prefixSize_partitionIndex h p.conjugate]
  have hp := elementaryProduct_prefixExponentSum_le p.parts
    (fun r hr ↦ (p.le_of_mem_parts hr).trans h) k hmem
  rw [elementaryExponent_parts_eq] at hp
  simpa only [prefixExponentSum, prefixSize, partitionVectorFinsupp_apply] using hp

end QtSelection.Macdonald
