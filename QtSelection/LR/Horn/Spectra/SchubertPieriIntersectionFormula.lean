import QtSelection.LR.Horn.Spectra.SchubertPieriInitialGenericCount
import QtSelection.LR.Horn.Spectra.SchubertPieriLayerAssembly

/-!
# The top-degree Schubert intersection formula

The initial pencil and subsequent stationary layers prove row
projection in every interior width. The established boundary-width
formulas and row associativity then identify every top-degree count
with its Littlewood–Richardson coefficient.
-/

noncomputable section

namespace QtSelection.LR.Horn

/-- In every ambient dimension the generic top-degree Schubert count
is the Littlewood–Richardson coefficient of its three labels. -/
theorem topDegreeSchubertIntersectionFormula (n : ℕ) : TopDegreeSchubertIntersectionFormula n := by
  apply topDegreeSchubertIntersectionFormula_of_pieriLayerCounts
  intro p d hp₀ hq hd hWidth A B R C hR hDeg
  have hD : 0 < d := Nat.zero_lt_of_lt hd
  let a := schubertPieriWord hq.le B
  let ha := strictAnti_schubertPieriWord hq.le B
  let z : Fin p := ⟨0,hp₀⟩
  apply nonempty_schubertPieriLayerCounts_of_initialCount hp₀ hq.le A B R C hWidth.le hD hR hDeg
  obtain ⟨f,hf,hCount⟩ := exists_principal_open_initialPieriCount hq.le hD hWidth.le A B R C hR hDeg
    a ha (pieriWordHeadPositions_schubertPieriWord hq.le B) z rfl
  exact ⟨f,hf,fun x hx ↦ (hCount x hx).2⟩

end QtSelection.LR.Horn
