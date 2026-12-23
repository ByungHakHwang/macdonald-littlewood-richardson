import QtSelection.LR.Horn.Spectra.SchubertSupportedPencilClosedness

/-!
# Closedness of the normalized terminal pencil incidence

The head flag inequalities and supported pencil condition give a
closed relation over the open set of invertible frames.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

variable {n : ℕ}

/-- The invertible frame locus for a three-frame pencil. -/
abbrev SchubertInvertibleTerminalBase (n : ℕ) :=
  {x : Frames n × ℂ // ∀ i, (parameterFrameMatrix x.1 i).det ≠ 0}

end QtSelection.LR.Horn
