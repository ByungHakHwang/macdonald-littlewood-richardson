import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartAffineCanonicalCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalResidualTransport

/-!
# Coefficient extension of canonical evaluation on the actual residual kernels
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator QtSelection.Algebra

universe u

set_option maxHeartbeats 2600000
set_option maxRecDepth 2600

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n)

local notation "C" => nestedChartRing S D E
local notation "j" => nestedChartToGlobal S D E hn (Nat.succ_pos n)
local notation "a" => nestedHilbertInclusion S n (n + 1)
local notation "d" => 2 * (n + 1)
local notation "idC" => AlgHom.id S C
local notation "pt[" f "]" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f)) ≫ (j)
local notation "F[" f "]" => nestedHilbertFirstFamily S n (n + 1) (pt[f] ≫ (a))
local notation "G[" f "]" => nestedHilbertSecondFamily S n (n + 1) (pt[f] ≫ (a))
local notation "h[" f "]" => nestedHilbert_affinePoint_containment S n (pt[f])
local notation "L[" f "]" => AffineFamily.containmentKernel (F[f]) (G[f]) (h[f])
local notation "P[" f "]" => adaptedNestedChartPointEquiv S D E ix hs hn (Nat.succ_pos n) f
local notation "e[" f "]" => chartPointResidualLineEquivFamily S D E ix hs hn f

variable {T : Type u} [CommRing T] [Algebra S T] (f : nestedChartRing S D E →ₐ[S] T)

omit [Algebra ℚ S] in
private theorem nestedChartRefinement_ambient_eq :
    pt[f] ≫ (a) = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (pt[idC] ≫ (a)) := by
  rw [show Spec.map (CommRingCat.ofHom (idC).toRingHom) = 𝟙 _ from Spec.map_id (CommRingCat.of C),
    Category.id_comp, Category.assoc]

omit [Algebra ℚ S] in
/-- The smaller family on an affine refinement is the coefficient extension of the chart family. -/
theorem nestedChartRefinement_smallFamily :
    (F[idC]).baseChange f.toRingHom = F[f] := by
  rw [← nestedHilbertFirstFamily_baseChange, nestedChartRefinement_ambient_eq S D E hn f]

omit [Algebra ℚ S] in
/-- The larger family on an affine refinement is the coefficient extension of the chart family. -/
theorem nestedChartRefinement_largeFamily :
    (G[idC]).baseChange f.toRingHom = G[f] := by
  rw [← nestedHilbertSecondFamily_baseChange, nestedChartRefinement_ambient_eq S D E hn f]

/-- Changing the chart coefficients acts on the kernel between the
actual two finite flat family quotients. -/
def nestedChartResidualCoefficientMap :
    letI : Algebra C T := f.toRingHom.toAlgebra
    L[idC] →ₗ[C] L[f] := by
  letI : Algebra C T := f.toRingHom.toAlgebra
  exact AffineFamily.containmentKernelCoefficientMapOfEq (h[idC]) (h[f])
    (nestedChartRefinement_smallFamily S D E hn f) (nestedChartRefinement_largeFamily S D E hn f)

include hDE in
/-- The canonical comparison on an affine refinement is naturally valued
in the dual of the embedded residual kernel there. -/
def chartAffineOpenCanonicalActualEquiv (hf : f.toRingHom.FormallyEtale) :
    ⋀[T]^(d) (KaehlerDifferential S T) ≃ₗ[T] Dual T L[f] :=
  (chartAffineOpenCanonicalEquiv S D E ix hs hn f hf hDE).trans (e[f]).symm.dualMap

/-- The coefficient map of top forms associated to the formally étale affine refinement. -/
def chartAffineOpenExteriorCoefficientMap (hf : f.toRingHom.FormallyEtale) :
    letI : Algebra C T := f.toRingHom.toAlgebra
    (⋀[C]^(d) (KaehlerDifferential S C)) →ₗ[C] (⋀[T]^(d) (KaehlerDifferential S T)) := by
  letI : Algebra C T := f.toRingHom.toAlgebra
  exact exteriorCoefficientMap (A := T) (d)
    (((chartRefinementKaehler S D E f hf).toLinearMap.restrictScalars C).comp
      (TensorProduct.mk C T (KaehlerDifferential S C) 1))

/-- The native chart canonical evaluation and the evaluation on its
affine refinement agree after changing the coefficients of both the
top form and the actual embedded residual vector. -/
theorem chartAffineOpenCanonicalActualEquiv_coefficient (hf : f.toRingHom.FormallyEtale)
    (x : ⋀[C]^(d) (KaehlerDifferential S C)) (y : L[idC]) :
    chartAffineOpenCanonicalActualEquiv S D E hDE ix hs hn f hf
      (chartAffineOpenExteriorCoefficientMap S D E f hf x) (nestedChartResidualCoefficientMap S D E hn f y) =
    f (nestedCanonicalSheafChartModuleEquiv S D E hDE ix hs hn x y) := by
  let : Algebra C T := f.toRingHom.toAlgebra
  have hQ : P[f] = (P[idC]).map (algebraMap C T) := by
    change P[f] = (P[idC]).map f.toRingHom
    simpa only [AlgHom.comp_id] using
      adaptedNestedChartPointEquiv_comp S D E ix hs hn (Nat.succ_pos n) (idC) f
  have hB₀ : (P[idC]).largerPoint.toOperators.ideal = (G[idC]).ideal := by
    simpa only [nestedChartAmbientPoint, Category.assoc] using
      adaptedNestedChartPoint_largerIdeal S D E ix hs hn (Nat.succ_pos n) (idC)
  have hS₀ : (P[idC]).smallerPoint.toOperators.ideal = (F[idC]).ideal := by
    simpa only [nestedChartAmbientPoint, Category.assoc] using
      adaptedNestedChartPoint_smallerIdeal S D E ix hs hn (Nat.succ_pos n) (idC)
  have hB₁ : (P[f]).largerPoint.toOperators.ideal = (G[f]).ideal := by
    simpa only [nestedChartAmbientPoint, Category.assoc] using
      adaptedNestedChartPoint_largerIdeal S D E ix hs hn (Nat.succ_pos n) f
  have hS₁ : (P[f]).smallerPoint.toOperators.ideal = (F[f]).ideal := by
    simpa only [nestedChartAmbientPoint, Category.assoc] using
      adaptedNestedChartPoint_smallerIdeal S D E ix hs hn (Nat.succ_pos n) f
  let u := nestedChartResidualCoefficientMap S D E hn f
  let z := (e[f]).symm (u y)
  have hY : HEq z (adaptedResidualLineCoefficientMap (S := T) (P[idC]) ((e[idC]).symm y)) :=
    adaptedResidualLineEquivFamily_symm_coefficient (P[idC]) (P[f]) hQ (h[idC]) (h[f])
      (nestedChartRefinement_smallFamily S D E hn f) (nestedChartRefinement_largeFamily S D E hn f)
      hB₀ hS₀ hB₁ hS₁ (e₀ := e[idC]) rfl (e₁ := e[f]) rfl (u := u) rfl y
  rw [nestedCanonicalSheafChartModuleEquiv]
  exact chartAffineOpenCanonicalEquiv_coefficient S D E hDE ix hs hn f hf x ((e[idC]).symm y) z hY

end QtSelection.Geometry.MonomialChart.Atlas
