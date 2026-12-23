import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualGlobalDeterminant

/-!
# Gluing the ordered canonical determinant comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character

universe u

private def moduleIsoOnRange {X Y : Scheme.{u}} {M G : X.Modules} (j : Y ⟶ X)
    [IsOpenImmersion j] (e : M.restrict j ≅ G.restrict j) :
    M.restrict j.opensRange.ι ≅ G.restrict j.opensRange.ι := by
  let f := j.isoOpensRange.inv
  have hf : f ≫ j = j.opensRange.ι := j.isoOpensRange_inv_comp
  let transport (Q : X.Modules) : Q.restrict j.opensRange.ι ≅ (Q.restrict j).restrict f :=
    (Scheme.Modules.restrictFunctorCongr hf).symm.app Q ≪≫
      (Scheme.Modules.restrictFunctorComp f j).app Q
  exact transport M ≪≫ (Scheme.Modules.restrictFunctor f).mapIso e ≪≫ (transport G).symm

private abbrev orderedCanonicalDualIndex (_K : Type u) (k : ℕ) := CompatibleNestedFerrersPair.{u} (k + 1)

variable (K : Type u) [Field K] (k : ℕ)

local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "M" => orderedNestedTwistedDualSheaf K k
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "I" => orderedCanonicalDualIndex K k

/-- The compatible Ferrers chart as an open immersion into the ordinary incidence. -/
def orderedCanonicalDualChart (i : I) :
    Spec (CommRingCat.of (nestedChartRing K i.val.1 i.val.2)) ⟶ N :=
  nestedChartToGlobal K i.val.1 i.val.2 (Nat.succ_pos k) (Nat.succ_pos (k + 1))

private instance orderedCanonicalDualChart_isOpenImmersion (i : I) :
    IsOpenImmersion (orderedCanonicalDualChart K k i) := by
  unfold orderedCanonicalDualChart
  infer_instance

/-- The compatible affine Ferrers opens on the ordinary nested incidence. -/
def orderedCanonicalDualChartOpen (i : I) : (N).Opens :=
  (orderedCanonicalDualChart K k i).opensRange

theorem iSup_orderedCanonicalDualChartOpen : (⨆ i, orderedCanonicalDualChartOpen K k i) = ⊤ :=
  (compatibleNestedChartOpenCover K (Nat.succ_pos k)).iSup_opensRange

variable [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

/-- The comparison on each compatible affine Ferrers chart. -/
def orderedCanonicalDualChartIso (i : I) :
    (M).restrict (orderedCanonicalDualChart K k i) ≅
      (G).restrict (orderedCanonicalDualChart K k i) :=
  let e := exists_ferrersWords_optionEquiv i.val.1 i.val.2 i.property
  orderedNestedCanonicalDualGlobalDeterminantRestrictIso K k i.val.1 i.val.2 i.property
    e.choose e.choose_spec.1 hSocle

/-- The comparison on the image of each compatible affine Ferrers chart,
with both sides obtained by restricting the actual global sheaves. -/
def orderedCanonicalDualChartOpenIso (i : I) :
    (M).restrict (orderedCanonicalDualChartOpen K k i).ι ≅
      (G).restrict (orderedCanonicalDualChartOpen K k i).ι :=
  moduleIsoOnRange (orderedCanonicalDualChart K k i) (orderedCanonicalDualChartIso K k hSocle i)

local notation "U" => orderedCanonicalDualChartOpen K k
local notation "e" => orderedCanonicalDualChartOpenIso K k hSocle

/-- Equality of the two chart comparisons on each common smaller open
gives an isomorphism between the global twisted dual and direct image. -/
def orderedCanonicalDualDeterminantIso
    (hcompat : ∀ i j ⦃W : (N).Opens⦄ (hi : W ≤ (U) i) (hj : W ≤ (U) j)
      (x : (M).val.obj (op W)),
      moduleMorphismOnOpen ((U) i) ((e) i).hom hi x = moduleMorphismOnOpen ((U) j) ((e) j).hom hj x) :
    M ≅ G :=
  moduleIsoGluing (U) (iSup_orderedCanonicalDualChartOpen K k) (e) hcompat

/-- The glued global isomorphism retains the specified affine chart comparisons. -/
theorem orderedCanonicalDualDeterminantIso_restrict
    (hcompat : ∀ i j ⦃W : (N).Opens⦄ (hi : W ≤ (U) i) (hj : W ≤ (U) j)
      (x : (M).val.obj (op W)),
      moduleMorphismOnOpen ((U) i) ((e) i).hom hi x = moduleMorphismOnOpen ((U) j) ((e) j).hom hj x)
    (i : I) :
    (Scheme.Modules.restrictFunctor ((U) i).ι).mapIso
      (orderedCanonicalDualDeterminantIso K k hSocle hcompat) = (e) i :=
  moduleIsoGluing_restrict (U) (iSup_orderedCanonicalDualChartOpen K k) (e) hcompat i

end QtSelection.Geometry.MonomialChart.Atlas
