import Mathlib.RingTheory.Ideal.Operations

/-!
# Joining an ideal with a finite intersection up to radical
-/

namespace QtSelection.Algebra

variable {R : Type*} [CommRing R]

private theorem radical_inf_sup (I L J : Ideal R) :
    ((I ⊓ L) ⊔ J).radical = (I ⊔ J).radical ⊓ (L ⊔ J).radical := by
  apply le_antisymm
  · exact le_inf (Ideal.radical_mono (sup_le_sup_right inf_le_left _))
      (Ideal.radical_mono (sup_le_sup_right inf_le_right _))
  · rw [← Ideal.radical_mul]
    apply Ideal.radical_mono
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    exact sup_le (sup_le (Ideal.mul_le_inf.trans le_sup_left)
      (Ideal.mul_le_inf.trans (inf_le_right.trans le_sup_right)))
      (sup_le (Ideal.mul_le_inf.trans (inf_le_left.trans le_sup_right))
        (Ideal.mul_le_inf.trans (inf_le_left.trans le_sup_right)))

/-- Intersecting a finite family, then adjoining an ideal and taking
the radical, is the intersection of the individual radical sums. -/
theorem radical_finsetInf_sup {α : Type*} (s : Finset α) (I : α → Ideal R) (J : Ideal R) :
    ((s.inf I) ⊔ J).radical = s.inf (fun a ↦ (I a ⊔ J).radical) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.inf_insert, radical_inf_sup, ih]

/-- The same identity for an indexed finite family, including the empty family. -/
theorem radical_iInf_sup_of_finite {α : Type*} [Finite α] (I : α → Ideal R) (J : Ideal R) :
    ((⨅ i, I i) ⊔ J).radical = ⨅ i, (I i ⊔ J).radical := by
  let _ := Fintype.ofFinite α
  simpa only [Finset.inf_univ_eq_iInf] using radical_finsetInf_sup Finset.univ I J

end QtSelection.Algebra
