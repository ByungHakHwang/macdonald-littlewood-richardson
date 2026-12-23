import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualAffineLinear
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalSheafProjective

/-!
# The actual residual line on a compatible Ferrers chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator QuadraticChart

universe u

variable (S : Type u) [CommRing S] [rat : Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n)

local notation "C" => nestedChartRing S D E
local notation "j" => nestedChartToGlobal S D E hn (Nat.succ_pos n)
local notation "a" => nestedHilbertToBase S n (n + 1)
local notation "iN" => nestedHilbertInclusion S n (n + 1)
local notation "f" => iN ≫ pullback.fst (hilbertToBase S n) (hilbertToBase S (n + 1))
local notation "g" => iN ≫ pullback.snd (hilbertToBase S n) (hilbertToBase S (n + 1))
local notation "F" => familyOfAffineHilbertPoint S n ((j) ≫ (f))
local notation "G" => familyOfAffineHilbertPoint S (n + 1) ((j) ≫ (g))
local notation "hj" => nestedChartToGlobal_over_base S D E hn (Nat.succ_pos n)
local notation "inc" => hilbertUniversalFamilyAffineContainment_le S (a) (f) (g)
  (nestedSecondUniversalIdeal_le_first S n) (j) (hj)
local notation "P" => universalAdaptedNestedPoint S D E ix hs hn (Nat.succ_pos n)
local notation "O" => SheafOfModules.unit (Scheme.ringCatSheaf (Spec (CommRingCat.of (C))))

/-- The distinguished residual coordinate in an adapted Ferrers frame
gives the actual affine quotient kernel as a free line. -/
def nestedResidualChartKernelScalarEquiv : AffineFamily.containmentKernel (F) (G) (inc) ≃ₗ[C] C := by
  let aC := AlgHom.id S (C)
  have hC : Spec.map (CommRingCat.ofHom aC.toRingHom) = 𝟙 (Spec (CommRingCat.of (C))) :=
    Spec.map_id (CommRingCat.of (C))
  have hb : (P).largerPoint.toOperators.ideal = (G).ideal := by
    simpa only [universalAdaptedNestedPoint, nestedHilbertSecondFamily,
      nestedChartAmbientPoint, hC, Category.id_comp, Category.assoc] using
      adaptedNestedChartPoint_largerIdeal S D E ix hs hn (Nat.succ_pos n) aC
  have hh : (P).smallerPoint.toOperators.ideal = (F).ideal := by
    simpa only [universalAdaptedNestedPoint, nestedHilbertFirstFamily,
      nestedChartAmbientPoint, hC, Category.id_comp, Category.assoc] using
      adaptedNestedChartPoint_smallerIdeal S D E ix hs hn (Nat.succ_pos n) aC
  exact (adaptedResidualLineEquivFamily (P) (F) (G) (inc) hb hh).symm.trans
    (adaptedResidualLineEquivScalar (P))

/-- The actual residual sheaf is trivialized on a compatible positive-length Ferrers chart. -/
def nestedResidualSheafChartTrivialIso : (nestedResidualSheaf S n).restrict (j) ≅ O :=
  nestedResidualAffineTildeIso S n (j) (hj) ≪≫
    (tilde.functor (CommRingCat.of (C))).mapIso
      (nestedResidualChartKernelScalarEquiv S D E ix hs hn).toModuleIso ≪≫ tildeSelf

/-- The canonical line on an adapted Ferrers chart is trivialized by the
dual of the distinguished residual coordinate. -/
def nestedCanonicalSheafChartTrivialIso (hDE : D.down.val.cells ⊆ E.down.val.cells) :
    (nestedHilbertCanonicalSheaf S n).restrict (j) ≅ O :=
  let idC := AlgHom.id S (C)
  let e := (chartPointResidualLineEquivFamily S D E ix hs hn idC).symm.trans
    (adaptedResidualLineEquivScalar (P))
  let d := e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf (C) (C) (C))
  nestedCanonicalSheafChartIso S D E hDE ix hs hn ≪≫
    (tilde.functor (CommRingCat.of (C))).mapIso d.toModuleIso ≪≫ tildeSelf

/-- The compatible Ferrers open cover trivializes the two actual line sheaves. -/
def nestedResidualCanonicalCoverTrivializations (hn : 0 < n) (i : CompatibleNestedFerrersPair.{u} n) :=
  let h := exists_ferrersWords_optionEquiv i.val.1 i.val.2 i.property
  (nestedResidualSheafChartTrivialIso S i.val.1 i.val.2 h.choose h.choose_spec.1 hn,
    nestedCanonicalSheafChartTrivialIso S i.val.1 i.val.2 h.choose h.choose_spec.1 hn i.property)

end QtSelection.Geometry.MonomialChart.Atlas
