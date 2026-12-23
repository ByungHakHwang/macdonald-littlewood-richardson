import QtSelection.Geometry.Canonical.ProjectiveTopTrace

/-!
# The trace on the canonical projective twist

In degree `-m` the only all-negative exponent vector is the vector with
all entries equal to `-1`. Its coefficient identifies the Laurent top
Čech quotient with the base ring.
-/

noncomputable section

namespace QtSelection.Geometry.Canonical.ProjectiveCech

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The distinguished Laurent monomial in the canonical projective twist. -/
def canonicalLaurentExponent : NegativeExponent m (-(m : ℤ)) :=
  ⟨⟨fun _ ↦ -1, by simp⟩, fun _ ↦ by change (-1 : ℤ) < 0; decide⟩

instance : Unique (NegativeExponent m (-(m : ℤ))) where
  default := canonicalLaurentExponent m
  uniq a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change a.val.val i = -1
    have h (j : Fin m) : a.val.val j ≤ -1 := by
      have hj := a.property j
      omega
    by_contra hne
    have hsum := Finset.sum_lt_sum (fun j _ ↦ h j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h i) hne⟩
    have he : (∑ j : Fin m, a.val.val j) = ∑ _ : Fin m, (-1 : ℤ) :=
      a.val.property.trans (by simp)
    exact hsum.ne he

/-- The canonical trace is coefficient extraction at the distinguished
monomial and is an isomorphism on the Laurent top quotient. -/
def canonicalTrace : TopQuotient R m (-(m : ℤ)) ≃ₗ[R] R :=
  (topQuotientEquivNegative R m (-(m : ℤ))).trans
    ((Finsupp.linearEquivFunOnFinite R R _).trans (LinearEquiv.funUnique _ R R))

@[simp]
theorem canonicalTrace_mk (v : LaurentTerm R m (-(m : ℤ))) :
    canonicalTrace R m (Submodule.Quotient.mk v) = v (canonicalLaurentExponent m).val :=
  topQuotientEquivNegative_mk R m (-(m : ℤ)) v (canonicalLaurentExponent m)

/-- A twist of degree greater than `-m` has zero Laurent top quotient. -/
theorem topQuotient_subsingleton_of_degree_gt (d : ℤ) (hd : -(m : ℤ) < d) :
    Subsingleton (TopQuotient R m d) := by
  let : IsEmpty (NegativeExponent m d) := ⟨fun a ↦ by
    have hsum : (∑ i : Fin m, a.val.val i) ≤ ∑ _ : Fin m, (-1 : ℤ) :=
      Finset.sum_le_sum (fun i _ ↦ by have h := a.property i; omega)
    rw [a.val.property] at hsum
    have hle : d ≤ -(m : ℤ) := hsum.trans_eq (by simp)
    exact (not_le_of_gt hd) hle⟩
  exact (topQuotientEquivNegative R m d).injective.subsingleton

end QtSelection.Geometry.Canonical.ProjectiveCech
