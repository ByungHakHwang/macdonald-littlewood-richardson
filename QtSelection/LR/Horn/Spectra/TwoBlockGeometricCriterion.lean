import QtSelection.LR.Horn.Spectra.GeometricHornIndices
import QtSelection.LR.Horn.Spectra.TraceUpperDegreeWallTests

/-!
# Geometric two-block Horn criterion

Every proper geometric Horn test is necessary by compression. At a
nonlocal realized point a common reducing split either crosses the trace
wall or supplies an active geometric Horn test. Hence the strict domain
has the crossing property and its weak closure gives sufficiency.
-/

noncomputable section

open Filter Set
open scoped ComplexOrder Topology

namespace QtSelection.LR.Horn

/-- All proper upper tests defined by universal complex flag incidence. -/
def geometricHornTests (n : ℕ) : Set (TraceUpperTest n) :=
  {w | GeometricHornIndices w.1 w.2.1 w.2.2}

theorem proper_of_mem_geometricHornTests {n : ℕ} {w : TraceUpperTest n}
    (hw : w ∈ geometricHornTests n) : w.Proper := by
  have h := (show GeometricHornIndices w.1 w.2.1 w.2.2 from hw).card_output
  refine ⟨Finset.card_pos.mp h.1, fun he ↦ (Nat.ne_of_lt h.2) ?_⟩
  change w.2.2 = Finset.univ at he
  rw [he, Finset.card_univ, Fintype.card_fin]

/-- Necessity of every geometric Horn upper test on zero-padded lists. -/
theorem TwoBlockSpectra.geometricHornTests {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁+r₂) → ℝ}
    (h : TwoBlockSpectra α β γ) : TraceUpperTests (geometricHornTests (r₁+r₂)) α β γ := by
  intro w hw
  exact (show GeometricHornIndices w.1 w.2.1 w.2.2 from hw).spectralSum_le
    (hermitianSpectra_of_twoBlockSpectra h)

/-- Nonlocal points strictly satisfying the geometric tests admit the
two-sided deformation across their active trace wall. -/
theorem traceUpperWallCrossings_geometricHornTests (p q : ℕ) :
    TraceUpperWallCrossings p q (geometricHornTests (p+q+1)) := by
  apply traceUpperWallCrossings_of_degreeWallTestSupport p q
  intro _ _ _ _ _ _ hAL hBL hAR hBR _ _ _ hα hβ hγ ha hb hc _ hp hq eA eB eC _ _ _ hD
  obtain ⟨I, J, K, hGeom, hEq⟩ := exists_geometricHornIndices_eq_of_padded_degree
    hAL hBL hAR hBR hα hβ hγ ha hb hc eA eB eC hp hq hD
  exact ⟨(I, J, K), hGeom, hEq⟩

/-- Two-block realizability for positive input lengths is equivalent to
trace equality and every proper geometric Horn test. The statement allows
repeated eigenvalues and zero entries. -/
theorem twoBlockSpectra_iff_trace_and_geometricHornTests_of_pos {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁+r₂) → ℝ}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    (hα₀ : ∀ i, 0 ≤ α i) (hβ₀ : ∀ j, 0 ≤ β j) (hγ₀ : ∀ k, 0 ≤ γ k) :
    TwoBlockSpectra α β γ ↔ TraceCondition α β γ ∧ TraceUpperTests (geometricHornTests (r₁+r₂)) α β γ := by
  cases r₂ with
  | zero => omega
  | succ q =>
    exact twoBlockSpectra_iff_trace_and_upperTests_of_wallCrossings h₁
      (fun _ ↦ proper_of_mem_geometricHornTests) (fun _ _ _ h ↦ h.geometricHornTests)
      (traceUpperWallCrossings_geometricHornTests r₁ q) hα hβ hγ hα₀ hβ₀ hγ₀

end QtSelection.LR.Horn
