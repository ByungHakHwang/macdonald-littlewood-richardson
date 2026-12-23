import QtSelection.LR.Horn.Spectra.SchubertChevalleyProjection

/-!
# Associativity for the geometric one-box factor

The four-flag enumerative projection, applied on both sides of the
complementary pairing, gives the one-box associativity identity.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The actual Grassmannian intersection numbers satisfy associativity
with a single-box factor. -/
theorem schubertIntersectionNumber_oneBox_associative [Fintype (SchubertLabel n p)]
    (hp : p ≤ n) (hp₀ : 0 < p) (hq : p < n) (R : SchubertLabel n p) (hR : R.val = rowShape 1)
    (A B C : SchubertLabel n p) :
    ∑ M, schubertIntersectionNumber hp A B M * schubertIntersectionNumber hp M R C =
    ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C :=
  rowPieriAssociative_at_fixedRow_of_schubertRowProjection hp R
    (fun X Y Z hD ↦ schubertRowProjection_one hp hp₀ hq X Y R Z hR hD) A B C

end QtSelection.LR.Horn
