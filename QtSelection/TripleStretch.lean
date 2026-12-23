module

public import QtSelection.Diagram

/-!
# Stretching a triple of diagrams
-/

@[expose] public section

namespace QtSelection.DiagramTriple

/-- Stretch each of the three diagrams horizontally. -/
def stretch (T : DiagramTriple) (n : ℕ) : DiagramTriple :=
  ⟨QtSelection.stretch n T.left, QtSelection.stretch n T.right,
    QtSelection.stretch n T.output⟩

end QtSelection.DiagramTriple
