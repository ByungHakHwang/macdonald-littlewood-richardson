import QtSelection.Geometry.Canonical.TensorPairingGluing
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualChartTrivial
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CanonicalZeroOne

/-!
# The canonical-residual pairing on the consecutive Hilbert incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}

local notation "X" => nestedHilbertScheme S n (n + 1)
local notation "C" => nestedHilbertCanonicalSheaf S n
local notation "R" => nestedResidualSheaf S n
local notation "𝒪" => SheafOfModules.unit

section Positive

variable (hn : 0 < n)

local notation "Cover" => compatibleNestedChartOpenCover S hn

/-- The image open of a compatible affine Ferrers chart. -/
def nestedCanonicalResidualChartOpen (i : CompatibleNestedFerrersPair.{u} n) : (X).Opens :=
  (nestedChartToGlobal S i.val.1 i.val.2 hn (Nat.succ_pos n)).opensRange

local notation "U" => nestedCanonicalResidualChartOpen S hn

/-- The coordinate trivialization of the actual canonical sheaf on the image
open of the compatible Ferrers chart. -/
def nestedCanonicalImageOpenTrivialization (i : CompatibleNestedFerrersPair.{u} n) :
    (C).restrict ((U) i).ι ≅ 𝒪 ((U) i).toScheme.ringCatSheaf :=
  moduleTrivializationOnRange (nestedChartToGlobal S i.val.1 i.val.2 hn (Nat.succ_pos n)) ((nestedResidualCanonicalCoverTrivializations S hn i).2)

/-- The coordinate trivialization of the actual residual sheaf on the image
open of the compatible Ferrers chart. -/
def nestedResidualImageOpenTrivialization (i : CompatibleNestedFerrersPair.{u} n) :
    (R).restrict ((U) i).ι ≅ 𝒪 ((U) i).toScheme.ringCatSheaf :=
  moduleTrivializationOnRange (nestedChartToGlobal S i.val.1 i.val.2 hn (Nat.succ_pos n)) ((nestedResidualCanonicalCoverTrivializations S hn i).1)

local notation "e" => nestedCanonicalImageOpenTrivialization S hn
local notation "f" => nestedResidualImageOpenTrivialization S hn

/-- Once the products of the two affine trivializations agree on the affine
overlap opens, they give a perfect pairing of the actual canonical and
residual line sheaves. -/
def nestedCanonicalResidualPairingIso
    (hoverlap : ∀ i j (W : (X).Opens), IsAffineOpen W → ∀
      (hi : W ≤ (U) i) (hj : W ≤ (U) j) (x : Γ((C), W)) (y : Γ((R), W)),
      moduleTrivializationOnOpen ((U) i) ((e) i) hi x *
        moduleTrivializationOnOpen ((U) i) ((f) i) hi y =
      moduleTrivializationOnOpen ((U) j) ((e) j) hj x *
        moduleTrivializationOnOpen ((U) j) ((f) j) hj y) :
    schemeModuleTensor (C) (R) ≅ 𝒪 (X).ringCatSheaf :=
  schemeModuleTensorTrivializationIso (U) (Cover).iSup_opensRange (e) (f)
    (moduleTrivializationProducts_eq_of_affine (U) (e) (f) hoverlap)

end Positive

/-- The actual canonical and residual lines for the zero and one incidence
have a perfect pairing obtained from their plane trivializations. -/
def nestedCanonicalResidualZeroOnePairingIso :
    schemeModuleTensor (nestedHilbertCanonicalSheaf S 0) (nestedResidualSheaf S 0) ≅
      𝒪 (nestedHilbertScheme S 0 1).ringCatSheaf := by
  let Y := nestedHilbertScheme S 0 1
  let U : Unit → Y.Opens := fun _ ↦ ⊤
  let e : ∀ i, (nestedHilbertCanonicalSheaf S 0).restrict (U i).ι ≅ 𝒪 (U i).toScheme.ringCatSheaf :=
    fun i ↦ (Scheme.Modules.restrictFunctor (U i).ι).mapIso
      (nestedCanonicalZeroOneTrivialIso S) ≪≫ Scheme.Modules.restrictUnitIso (U i).ι
  let f : ∀ i, (nestedResidualSheaf S 0).restrict (U i).ι ≅ 𝒪 (U i).toScheme.ringCatSheaf :=
    fun i ↦ (Scheme.Modules.restrictFunctor (U i).ι).mapIso
      (nestedResidualZeroOneTrivialIso S) ≪≫ Scheme.Modules.restrictUnitIso (U i).ι
  apply schemeModuleTensorTrivializationIso U (by simp [U]) e f
  rintro ⟨⟩ ⟨⟩ _ _ _ _ _
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
