import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedDeterminantLine
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicGaugeQuotient
import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Constant ranks of the projective terms of the adapted tangent complex
-/

noncomputable section

namespace QtSelection.Geometry.NestedCommutator

open Module MonomialChart QuadraticChart

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e)

local notation "Par" => linePreserving (R := R) (ι := ι)
local notation "Kernel" => LinearMap.ker (lineMoment P.x P.y)
local notation "Image" => LinearMap.ker (canonicalLineMomentTest P)
local notation "Slice" => AdaptedDirectionSlice P
local notation "W" => (Plane (R := R) ⧸ P.smallerPoint.toOperators.ideal)
local notation "Test" => Dual R W × R
local notation "V" => (Option ι → R)
local notation "ParEntries" => ((Option ι × ι) ⊕ Unit)

local instance projectiveComplexMomentKernelGroup : AddCommGroup ↥Kernel := (Kernel).addCommGroup
local instance projectiveComplexTestKernelGroup : AddCommGroup ↥Image := (Image).addCommGroup
local instance projectiveComplexSliceGroup : AddCommGroup ↥Slice := (Slice).addCommGroup
local instance projectiveComplexFramedGroup : AddCommGroup (FramedDirections P) :=
  inferInstanceAs (AddCommGroup (↥Kernel × V))

theorem adaptedMomentKernel_finite_projective :
    Module.Finite R Kernel ∧ Module.Projective R Kernel :=
  lineMomentKernel_finite_projective P.x P.y P.commute P.vector e P.someWord P.lastWord

/-- The three varying terms of the adapted split complex have constant
stalk rank, determined by the size of the frame. -/
theorem adaptedComplex_rankAtStalk (x : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) Image x = Fintype.card ParEntries - (Fintype.card ι + 1) ∧
    Module.rankAtStalk (R := R) Kernel x = Fintype.card ParEntries + (Fintype.card ι + 1) ∧
    Module.rankAtStalk (R := R) Slice x = 2 * (Fintype.card ι + 1) := by
  let _ : Nontrivial R := x.nontrivial
  let bP := linePreservingBasis (R := R) (ι := ι)
  let bV := Pi.basisFun R (Option ι)
  let bW := P.smallerPoint.toOperators.quotientBasis
  let _ : Module.Finite R Par := Module.Finite.of_basis bP
  let _ : Module.Free R Par := Module.Free.of_basis bP
  let _ : Module.Finite R V := Module.Finite.of_basis bV
  let _ : Module.Free R V := Module.Free.of_basis bV
  let _ : Module.Finite R (Dual R W) := Module.Finite.of_basis bW.dualBasis
  let _ : Module.Free R (Dual R W) := Module.Free.of_basis bW.dualBasis
  let _ : Module.Finite R Image := (canonicalTestKernel_finite_projective P).1
  let _ : Module.Projective R Image := (canonicalTestKernel_finite_projective P).2
  let _ : Module.Finite R Kernel := (adaptedMomentKernel_finite_projective P).1
  let _ : Module.Projective R Kernel := (adaptedMomentKernel_finite_projective P).2
  let _ : Module.Finite R Slice := (adaptedSlice_finite_projective P).1
  let _ : Module.Projective R Slice := (adaptedSlice_finite_projective P).2
  have ht := congrFun (Module.rankAtStalk_eq_of_equiv (adaptedTestSplitEquiv P)) x
  have hm := congrFun (Module.rankAtStalk_eq_of_equiv (adaptedMomentSplitEquiv P)) x
  have hg := congrFun (Module.rankAtStalk_eq_of_equiv (adaptedGaugeSplitEquiv P)) x
  rw [Module.rankAtStalk_prod, Module.rankAtStalk_prod, Module.rankAtStalk_self] at ht
  change Module.rankAtStalk (↥Par) x =
    Module.rankAtStalk (↥Image) x + (Module.rankAtStalk (Dual R W) x + 1) at ht
  rw [Module.rankAtStalk_eq_finrank_of_free (M := ↥Par),
    Module.rankAtStalk_eq_finrank_of_free (M := Dual R W),
    Module.finrank_eq_card_basis bP, Module.finrank_eq_card_basis bW.dualBasis] at ht
  change Fintype.card ParEntries =
    Module.rankAtStalk (↥Image) x + (Fintype.card ι + 1) at ht
  rw [Module.rankAtStalk_prod, Module.rankAtStalk_prod,
    Module.rankAtStalk_eq_finrank_of_free (M := ↥Par), Module.finrank_eq_card_basis bP] at hm
  change Fintype.card ParEntries + Fintype.card ParEntries =
    Module.rankAtStalk (↥Kernel) x + Module.rankAtStalk (↥Image) x at hm
  change Module.rankAtStalk (↥Kernel × V) x = Module.rankAtStalk (↥Par × ↥Slice) x at hg
  rw [Module.rankAtStalk_prod, Module.rankAtStalk_prod,
    Module.rankAtStalk_eq_finrank_of_free (M := ↥Par),
    Module.rankAtStalk_eq_finrank_of_free (M := V),
    Module.finrank_eq_card_basis bP, Module.finrank_eq_card_basis bV, Fintype.card_option] at hg
  change Module.rankAtStalk (↥Kernel) x + (Fintype.card ι + 1) =
    Fintype.card ParEntries + Module.rankAtStalk (↥Slice) x at hg
  omega

end QtSelection.Geometry.NestedCommutator
