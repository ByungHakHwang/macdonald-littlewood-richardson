import QtSelection.Geometry.Polygraph.SpecialArrangementNestedBasis

/-!
# Kernel bases from any global lifted bases

The nested special arrangements need only the two global monomial bases.
This form applies directly to bases obtained by descent from vertical opens.
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

open Module

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]
variable {β : Type*} {small large : Finset ι} (h : small ⊆ large) (added : Finset κ)
variable (smaller larger : β → ℕ) (hcut : smaller ≤ larger)

local notation "V" => VerticalRing R ι
local notation "f" => AlgHom.toLinearMap (specialArrangementRestriction R ι κ h added)
local notation "idx" => cutoffIndexEmbedding hcut

variable (b : Module.Basis (Σ j : β, Fin (larger j)) (VerticalRing R ι)
  (SpecialArrangementRing R ι κ large added))
variable (c : Module.Basis (Σ j : β, Fin (smaller j)) (VerticalRing R ι)
  (SpecialArrangementRing R ι κ small added))

/-- Correct the lifted powers which do not occur in the smaller basis. -/
def specialArrangementKernelBasisOfLiftedBases (hf : ∀ j, f (b (idx j)) = c j) :
    Basis {j : Σ i : β, Fin (larger i) // j ∉ Set.range idx} V (LinearMap.ker f) :=
  splitBasisKernel b c idx f hf

end QtSelection.Geometry.Polygraph
