import QtSelection.Hook

/-!
# Hooks of bounded leg
-/

namespace QtSelection

/-- Regard a hook of bounded leg as an unrestricted hook. -/
def finiteLegHook (N : ℕ) : (ℕ × Fin N) ↪ Hook :=
  ⟨fun p => (p.1, p.2.val), fun _ _ h =>
    Prod.ext (congrArg (fun p : Hook => p.1) h)
      (Fin.eq_of_val_eq (congrArg (fun p : Hook => p.2) h))⟩

end QtSelection
