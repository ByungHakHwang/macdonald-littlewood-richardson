import QtSelection.LR.Cone.Integral
import QtSelection.LR.Hive.Saturation
import PartitionDivision.TauCeti.Combinatorics.Young.OfRowLens

/-!
# Real hive boundary cone and Littlewood–Richardson support

A feasible integral hive with nonnegative input rows gives a triple
of Young diagrams with positive Littlewood–Richardson coefficient.
The real cone is the closure of the rays through these triples.
-/

namespace QtSelection.LR.Cone

open Hive

variable {n : ℕ}

private theorem exists_diagram_of_integral_rows (row : Fin n → ℤ) (ha : Antitone row)
    (hn : ∀ i, 0 ≤ row i) :
    ∃ d : YoungDiagram, d.colLen 0 ≤ n ∧ ∀ i : Fin n, (d.rowLen i : ℤ) = row i := by
  let f := fun i => (row i).toNat
  have hf : Antitone f := fun _ _ hij => Int.toNat_le_toNat (ha hij)
  refine ⟨YoungDiagram.ofRowLensFin f hf, YoungDiagram.colLen_zero_ofRowLensFin_le f hf, ?_⟩
  intro i
  rw [YoungDiagram.rowLen_ofRowLensFin f hf i]
  exact Int.toNat_of_nonneg (hn i)

/-- An integral positive hive boundary arises from Young diagrams with a positive
Littlewood–Richardson coefficient at the same rank. -/
theorem exists_positive_coefficient_of_integral_boundary {b : HiveBoundary n ℤ}
    (h : Nonempty (Fibre b)) (hL : ∀ i, 0 ≤ b.1 i) (hR : ∀ i, 0 ≤ b.2.1 i) :
    ∃ lam mu nu : YoungDiagram, lam.colLen 0 ≤ n ∧ mu.colLen 0 ≤ n ∧ nu.colLen 0 ≤ n ∧
      0 < coefficient lam mu nu ∧ shapeBoundary n lam mu nu = b := by
  have hb := realBoundary_mem_positiveBoundary h hL hR
  obtain ⟨_, haL, haR, haO⟩ := constraints_of_mem_positiveBoundary hb
  have mL : Antitone b.1 := by
    intro i j hij
    have h := haL hij
    change (b.1 j : ℝ) ≤ (b.1 i : ℝ) at h
    exact_mod_cast h
  have mR : Antitone b.2.1 := by
    intro i j hij
    have h := haR hij
    change (b.2.1 j : ℝ) ≤ (b.2.1 i : ℝ) at h
    exact_mod_cast h
  have mO : Antitone b.2.2 := by
    intro i j hij
    have h := haO hij
    change (b.2.2 j : ℝ) ≤ (b.2.2 i : ℝ) at h
    exact_mod_cast h
  have hO (i : Fin n) : 0 ≤ b.2.2 i := by
    have h := output_nonneg_of_mem_positiveBoundary hb i
    change 0 ≤ (b.2.2 i : ℝ) at h
    exact_mod_cast h
  obtain ⟨lam, hlam, eL⟩ := exists_diagram_of_integral_rows b.1 mL hL
  obtain ⟨mu, hmu, eR⟩ := exists_diagram_of_integral_rows b.2.1 mR hR
  obtain ⟨nu, hnu, eO⟩ := exists_diagram_of_integral_rows b.2.2 mO hO
  have he : shapeBoundary n lam mu nu = b := by
    ext i
    · exact eL i
    · exact eR i
    · exact eO i
  refine ⟨lam, mu, nu, hlam, hmu, hnu, (coefficient_pos_iff_nonempty_hive hlam hmu hnu).mpr ?_, he⟩
  rwa [he]

/-- Nonnegative real multiples of boundary vectors of positive Littlewood–Richardson triples. -/
def coefficientRays (n : ℕ) : Set (HiveBoundary n ℝ) :=
  {x | ∃ (lam mu nu : YoungDiagram) (t : ℝ), lam.colLen 0 ≤ n ∧ mu.colLen 0 ≤ n ∧
    nu.colLen 0 ≤ n ∧ 0 < coefficient lam mu nu ∧ 0 ≤ t ∧
    t • realBoundary (shapeBoundary n lam mu nu) = x}

theorem coefficientRays_eq_integralBoundaryRays (n : ℕ) :
    coefficientRays n = integralBoundaryRays n := by
  ext x
  constructor
  · rintro ⟨lam, mu, nu, t, hlam, hmu, hnu, hc, ht, hx⟩
    exact ⟨shapeBoundary n lam mu nu, t,
      (coefficient_pos_iff_nonempty_hive hlam hmu hnu).mp hc,
      (fun _ => Int.natCast_nonneg _), (fun _ => Int.natCast_nonneg _), ht, hx⟩
  · rintro ⟨b, t, hb, hL, hR, ht, hx⟩
    obtain ⟨lam, mu, nu, hlam, hmu, hnu, hc, rfl⟩ :=
      exists_positive_coefficient_of_integral_boundary hb hL hR
    exact ⟨lam, mu, nu, t, hlam, hmu, hnu, hc, ht, hx⟩

/-- The real positive hive boundary cone is the closure of rays through positive
Littlewood–Richardson triples of the given rank. -/
theorem closure_coefficientRays (n : ℕ) :
    closure (coefficientRays n) = positiveBoundary n := by
  rw [coefficientRays_eq_integralBoundaryRays, closure_integralBoundaryRays]

/-- On a diagram triple, membership in the real hive boundary cone is
equivalent to positivity of the actual Littlewood–Richardson coefficient. -/
theorem coefficient_pos_iff_mem_positiveBoundary {lam mu nu : YoungDiagram}
    (hL : lam.colLen 0 ≤ n) (hM : mu.colLen 0 ≤ n) (hN : nu.colLen 0 ≤ n) :
    0 < coefficient lam mu nu ↔ realBoundary (shapeBoundary n lam mu nu) ∈ positiveBoundary n := by
  rw [coefficient_pos_iff_nonempty_hive hL hM hN]
  constructor
  · intro h
    exact realBoundary_mem_positiveBoundary h (fun _ ↦ Int.natCast_nonneg _)
      (fun _ ↦ Int.natCast_nonneg _)
  · intro h
    exact Saturation.nonempty_integerFibre_of_realFibre (mem_positiveBoundary_iff.mp h).1

end QtSelection.LR.Cone
