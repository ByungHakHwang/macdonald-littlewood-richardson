import QtSelection.Geometry.Polygraph.Arrangements

/-!
# Initial segments in Haiman's arrangements

These are the two initial segments and exponent support used in Haiman §4.3.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (R : Type u) [CommRing R] {n l : ℕ}

/-- The first `r` labels in `Fin n`. -/
def labelPrefix (n r : ℕ) : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < r

@[simp] theorem mem_labelPrefix (r : ℕ) (i : Fin n) : i ∈ labelPrefix n r ↔ i.val < r := by
  simp [labelPrefix]

/-- The original labels used by the first `k` additional points. -/
def prefixImage (f : Fin l → Fin n) (k : ℕ) : Finset (Fin n) := (labelPrefix l k).image f

/-- Haiman's `S_k(e,f)`, the labels in the exponent support or the assignment prefix. -/
def usedLabels (e : Fin n → ℕ) (f : Fin l → Fin n) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun s ↦ 0 < e s) ∪ prefixImage f k

/-- The defining ideal `I(m,r,k)` using initial segments of the two label lists. -/
abbrev prefixArrangementIdeal (n l m r k : ℕ) : Ideal (CoordinateRing R (Fin n) (Fin l)) :=
  arrangementIdeal R (Fin n) (Fin l) m (labelPrefix n r) (labelPrefix l k)

theorem mem_prefixArrangementIdeal_iff {m r k : ℕ} (p : CoordinateRing R (Fin n) (Fin l)) :
    p ∈ prefixArrangementIdeal R n l m r k ↔
      ∀ c : ArrangementSection (Fin n) (Fin l) m (labelPrefix n r) (labelPrefix l k),
        arrangementSectionEval R (Fin n) (Fin l) c p = 0 :=
  mem_arrangementIdeal_iff R (Fin n) (Fin l) m _ _ p

end QtSelection.Geometry.Polygraph.RankTwo
