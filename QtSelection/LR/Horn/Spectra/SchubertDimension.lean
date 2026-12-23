import QtSelection.LR.Horn.Spectra.SchubertTrace
import QtSelection.LR.Horn.IntegralLists
import QtSelection.LR.Hive.Bridge.Schur
import QtSelection.LR.Horn.Spectra.Symmetries

/-!
# A dimension bound inside a common flag step

Two subspaces of a common subspace `U` meet in dimension at least the
excess of their dimensions over `dim U`.
-/

noncomputable section

namespace QtSelection.LR.Horn

section Subspaces

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- A relative dimension bound for two subspaces inside a common flag step. -/
theorem finrank_inf_add_ge_of_le {S T U : Submodule ℂ E}
    (hSU : S ≤ U) (hTU : T ≤ U) :
    Module.finrank ℂ S + Module.finrank ℂ T ≤
      Module.finrank ℂ U + Module.finrank ℂ ↥(S ⊓ T) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq S T]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_le hSU hTU)) _

end Subspaces

end QtSelection.LR.Horn
