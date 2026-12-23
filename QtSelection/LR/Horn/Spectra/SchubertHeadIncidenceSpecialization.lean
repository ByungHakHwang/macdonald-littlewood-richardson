import QtSelection.LR.Horn.Spectra.CompactIncidenceSpecialization
import QtSelection.LR.Horn.Spectra.SchubertHeadIncidenceProjection
import QtSelection.LR.Horn.Spectra.SchubertHeadIntersectionNumbers

/-!
# Specialization of the enumerative head-flag intersection number

The generic count on compact Grassmannian fibres coincides with the
intersection number defined by the coordinate fibres. A finite regular
specialization can therefore compute the same number.
-/

noncomputable section

open Set Filter Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n r : ℕ} {ρ : Type*} [Fintype ρ]

private abbrev FrameIndex (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n

/-- The enumerative head flag intersection number is the constant finite
size of the compact Grassmannian fibres on a principal open admitting
local inverse charts. -/
theorem exists_compact_card_eq_headFlagIntersectionNumber (K : ρ → Finset (Fin n))
    (hK : ∀ j, (K j).card = r) (hr : r ≤ n)
    (hDeg : r*(n-r) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (r*(n-r))) :
    ∃ (f : MvPolynomial (FrameIndex ρ n) ℂ), f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
      Finite (CompactIncidenceFiber (headFlagIncidenceSet K r) x) ∧
      Nat.card (CompactIncidenceFiber (headFlagIncidenceSet K r) x) = headFlagIntersectionNumber K hK hr hDeg ∧
      ∀ p : headFlagIncidenceSet K r, p.val.2 = x →
        ∃ U : OpenPartialHomeomorph (headFlagIncidenceSet K r) (FrameIndex ρ n → ℂ),
          p ∈ U.source ∧ EqOn U (fun w : headFlagIncidenceSet K r ↦ w.val.2) U.source := by
  obtain ⟨f, m, hf, hF⟩ := exists_principal_open_count_and_charts_headFlagIncidence K hK hr hDeg
  obtain ⟨g, hg, hG⟩ := exists_card_eq_headFlagIntersectionNumber K hK hr hDeg
  obtain ⟨x, hx⟩ := (dense_eval_ne_zero (mul_ne_zero hf hg)).nonempty
  change MvPolynomial.eval x (f*g) ≠ 0 at hx
  rw [map_mul, mul_ne_zero_iff] at hx
  have hm : m = headFlagIntersectionNumber K hK hr hDeg :=
    ((hF x hx.1).2.2.1).symm.trans ((Nat.card_congr (headFlagIncidenceFiberEquiv K r x)).trans ((hG x hx.2).2.2))
  exact ⟨f, hf, fun y hy ↦ hm ▸ hF y hy⟩

/-- A finite special head-flag incidence with local inverse charts
computes the enumerative head-flag intersection number. -/
theorem card_compactHeadFlagIncidence_eq_headFlagIntersectionNumber (K : ρ → Finset (Fin n))
    (hK : ∀ j, (K j).card = r) (hr : r ≤ n)
    (hDeg : r*(n-r) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (r*(n-r)))
    (x : FrameIndex ρ n → ℂ) (hFin : Finite (CompactIncidenceFiber (headFlagIncidenceSet K r) x))
    (hLocal : ∀ p : headFlagIncidenceSet K r, p.val.2 = x →
      ∃ U : OpenPartialHomeomorph (headFlagIncidenceSet K r) (FrameIndex ρ n → ℂ),
        p ∈ U.source ∧ EqOn U (fun w : headFlagIncidenceSet K r ↦ w.val.2) U.source) :
    Nat.card (CompactIncidenceFiber (headFlagIncidenceSet K r) x) = headFlagIntersectionNumber K hK hr hDeg := by
  obtain ⟨f, hf, hGeneric⟩ := exists_compact_card_eq_headFlagIntersectionNumber K hK hr hDeg
  exact card_compactIncidenceFiber_eq_of_dense _ (isClosed_headFlagIncidenceSet K r) x hFin hLocal
    (dense_eval_ne_zero hf) (fun y hy ↦ (hGeneric y hy).2.2.1)

end QtSelection.LR.Horn
