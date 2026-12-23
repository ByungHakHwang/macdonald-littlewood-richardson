import QtSelection.Geometry.Polygraph.SpecialArrangementCommonBasis
import QtSelection.Geometry.Polygraph.SpecialArrangementKernelGrading
import QtSelection.Geometry.Polygraph.SpecialArrangementKernelExtendedIdeal

/-!
# Common homogeneous kernel bases of nested special arrangements
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [Fintype κ] [LinearOrder ι]

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "ct" g:max o:max a:max => specialArrangementBasisCutoff K ι κ g o a
local notation "ce" g:max a:max h:max => cutoffIndexEmbedding (specialArrangementBasisCutoff_monotone K ι κ g a h)
local notation "gs" g:max o:max a:max => hasSpecialArrangementGroundBasis K ι κ g o a
local notation "blift" g:max o:max a:max h:max => specialArrangementBasisOfCommonBasis K ι κ g o a h

private theorem commonLiftedBases_match {β : Type*} (ground : Module.Basis β V A)
    {small large : Finset ι} (h : small ⊆ large) (added : Finset κ)
    (hLarge : gs ground large added) (hSmall : gs ground small added)
    (j : Σ i : β, Fin ((ct ground small added) i)) :
    (specialArrangementRestriction K ι κ h added).toLinearMap
      ((blift ground large added hLarge) ((ce ground added h) j)) =
      (blift ground small added hSmall) j := by
  simp only [specialArrangementBasisOfCommonBasis_apply, AlgHom.toLinearMap_apply, specialArrangementRestriction_mk]
  rfl

/-- Correct the unmatched monomial lifts to obtain the common kernel basis
for the restriction to a smaller special arrangement. -/
def specialArrangementKernelBasisOfCommonBasis {β : Type*} (ground : Module.Basis β V A)
    {small large : Finset ι} (h : small ⊆ large) (added : Finset κ)
    (hLarge : gs ground large added) (hSmall : gs ground small added) :
    Module.Basis {j : Σ i : β, Fin ((ct ground large added) i) // j ∉ Set.range (ce ground added h)}
      V (specialArrangementRestriction K ι κ h added).toLinearMap.ker :=
  specialArrangementKernelBasisOfLiftedBases K ι κ h added (ct ground small added) (ct ground large added)
    (specialArrangementBasisCutoff_monotone K ι κ ground added h)
    (blift ground large added hLarge) (blift ground small added hSmall)
    (commonLiftedBases_match K ι κ ground h added hLarge hSmall)

/-- The restriction kernel's basis contains a selected subset for every
intersection with an extended ground ideal compatible with the ground basis. -/
theorem specialArrangementKernelBasisOfCommonBasis_span_extendedArrangement {β : Type*}
    (ground : Module.Basis β V A) {small large : Finset ι} (h : small ⊆ large) (added : Finset κ)
    (hLarge : gs ground large added) (hSmall : gs ground small added)
    (m : ℕ) (original : Finset ι) (excluded : Finset κ) (s : Set β)
    (hs : (arrangementIdeal K ι κ m original excluded).restrictScalars V =
      Submodule.span V (ground '' s)) :
    let S := SpecialArrangementRing K ι κ large added
    let bk := specialArrangementKernelBasisOfCommonBasis K ι κ ground h added hLarge hSmall
    Submodule.span V ((fun j ↦ (bk j : S)) '' {j | j.val.1 ∈ s}) =
      ((arrangementIdeal K ι κ m original excluded).map (algebraMap A S)).restrictScalars V ⊓
        (specialArrangementRestriction K ι κ h added).toLinearMap.ker :=
  specialArrangementKernelBasisOfLiftedBases_span_extendedIdeal K ι κ h added
    (ct ground small added) (ct ground large added)
    (specialArrangementBasisCutoff_monotone K ι κ ground added h)
    (blift ground large added hLarge) (blift ground small added hSmall)
    (commonLiftedBases_match K ι κ ground h added hLarge hSmall)
    (arrangementIdeal K ι κ m original excluded) s
    (specialArrangementBasisOfCommonBasis_span_extendedArrangement K ι κ ground large added
      hLarge m original excluded s hs)
    (specialArrangementBasisOfCommonBasis_span_extendedArrangement K ι κ ground small added
      hSmall m original excluded s hs)

/-- A corrected basis vector has a representative with coefficients in one
horizontal degree if the ground basis was homogeneous. -/
theorem specialArrangementKernelBasisOfCommonBasis_exists_homogeneousCoefficients {β : Type*}
    (ground : Module.Basis β V A) {small large : Finset ι} (h : small ⊆ large) (added : Finset κ)
    (hLarge : gs ground large added) (hSmall : gs ground small added)
    (degree : β → ℕ) (hDegree : ∀ i, ground i ∈ horizontalDegreeModule K ι κ (degree i))
    (j : {j : Σ i : β, Fin ((ct ground large added) i) // j ∉ Set.range (ce ground added h)}) :
    ∃ p : Polynomial A,
      (∀ n : ℕ, p.coeff n ∈ horizontalDegreeModule K ι κ (degree j.val.1)) ∧
      Ideal.Quotient.mk (specialArrangementIdeal K ι κ large added) p =
        (specialArrangementKernelBasisOfCommonBasis K ι κ ground h added hLarge hSmall j).val :=
  specialArrangementKernelBasisOfLiftedBases_exists_homogeneousCoefficients
    K ι κ h added (ct ground small added) (ct ground large added)
    (specialArrangementBasisCutoff_monotone K ι κ ground added h) ground degree hDegree
    (blift ground large added hLarge) (blift ground small added hSmall)
    (specialArrangementBasisOfCommonBasis_apply K ι κ ground large added hLarge)
    (specialArrangementBasisOfCommonBasis_apply K ι κ ground small added hSmall)
    (commonLiftedBases_match K ι κ ground h added hLarge hSmall) j

end QtSelection.Geometry.Polygraph
