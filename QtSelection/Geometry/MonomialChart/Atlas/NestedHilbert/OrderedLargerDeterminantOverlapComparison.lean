import QtSelection.Geometry.Canonical.AffineDeterminantTensorFunctional
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantFerrersFrame
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantOverlapPolynomialGenerators
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapStructure

/-!
# Compatibility of larger determinant coordinates on the common ordered open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private theorem moduleCoordinate_eq_of_commonEvaluation
    {S : Type u} [CommRing S] {M W B : ModuleCat.{u} S}
    (e : M ≅ W) (f : W ⟶ B) (g : M ⟶ B)
    {ι : Type u} (s : ι → M) (hs : Submodule.span S (Set.range s) = ⊤)
    (hf : ∀ i, f (e.hom (s i)) = g (s i)) (hg : Function.Injective g)
    (x : M) (y : W) (hy : f y = g x) : e.hom x = y := by
  have h : f.hom.comp e.hom.hom = g.hom := LinearMap.ext_on_range hs hf
  let z := e.inv y
  have hz : e.hom z = y := e.inv_hom_id_apply y
  have hEval : f (e.hom z) = g z := LinearMap.congr_fun h z
  have hSame : g x = g z := (hy.symm.trans (congrArg f hz).symm).trans hEval
  exact (congrArg e.hom (hg hSame)).trans hz

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "R" => nestedChartRing K D E
local notation "R'" => nestedChartRing K D' E'
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "A'" => nestedOrderedChartTensorRing K D' E'
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "V" => (j).opensRange ⊓ (j').opensRange
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "P" => (Scheme.Modules.pushforward (orderedNestedFirstToNested K k)).obj
  (SheafOfModules.unit (orderedNestedFirstScheme K k).ringCatSheaf)
local notation "S" => Γ(N, V)
local notation "B₁" => orderedChartFiberRing K D T
local notation "β" => orderedChartFiberOverlapEquiv K D D' hn T
  (orderedNestedOverlapSmaller_classifying_eq K k D D' E E')
local notation "α₁" => orderedChartFiberCoefficientHom K D R T
  (orderedNestedOverlapFirstCoeffOverSmaller K k D E D' E')
local notation "α₂" => orderedChartFiberCoefficientHom K D' R' T
  (orderedNestedOverlapSecondCoeffOverSmaller K k D E D' E')
local notation "σ" => nestedChartOverlapSectionIso K (n := k + 1) hn D D' E E'
local notation "γ" => orderedNestedOverlapSectionIso K k D E D' E'
local notation "res" => ModuleCat.restrictScalars ((σ).hom.hom)
local notation "B₁T" => (ModuleCat.restrictScalars (algebraMap T B₁)).obj (ModuleCat.of B₁ B₁)
local notation "H[" C "," F "]" => ModuleCat.of C (Module.Dual C (⋀[C]^((k + 1) + 1)
  (Plane («R» := C) ⧸ (F).ideal)))
local notation "F[" D "," E "]" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  (orderedNestedTensorChartBasePoint K k D E ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "v" => largerFerrersDeterminantFramePolynomials K k E
local notation "Eval[" C "," L "," F "]" => affineDeterminantTensorFunctional C L (H[C,F])
  (Module.Dual.eval C (⋀[C]^((k + 1) + 1) (Plane («R» := C) ⧸ (F).ideal))
    (exteriorPower.ιMulti C ((k + 1) + 1) (fun i ↦ Ideal.Quotient.mk (F).ideal
      (MvPolynomial.map (algebraMap K C) ((v) i)))))
local notation "s₁" => orderedNestedOverlapDeterminantGenerator_first K k D E D' E'
local notation "s₂" => orderedNestedOverlapDeterminantGenerator_second K k D E D' E'
local notation "N₁" => (ModuleCat.restrictScalars (algebraMap T B₁)).obj
  (ModuleCat.of B₁ (B₁ ⊗[T] H₁))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra
  orderedNestedOverlapSecondSmallerAlgebra

private def orderedLargerDeterminantOverlapScalarEvaluation :
    (P).val.obj (op V) ≅ (res).obj (B₁T) := by
  let e := (γ).commRingCatIsoToRingEquiv
  let t : (P).val.obj (op V) ≃ₗ[S] (res).obj (B₁T) :=
    { __ := e.toAddEquiv
      map_smul' := fun r z ↦ by
        exact orderedNestedOverlapSectionIso_smul K k D E D' E' r z }
  exact t.toModuleIso

/-- Evaluation on the larger Ferrers polynomial wedge, in the common
ordered algebra coordinates. -/
def orderedLargerDeterminantOverlapPolynomialEvaluation :
    (G).val.obj (op V) ⟶ (res).obj (B₁T) :=
  (orderedNestedLargerDeterminantDirectImagePolynomialEvaluation K k (v)).val.app (op V) ≫
    (orderedLargerDeterminantOverlapScalarEvaluation K k D E D' E').hom

local notation "q" => orderedLargerDeterminantOverlapPolynomialEvaluation K k D E D' E'

/-- The common polynomial test on the first native generators. -/
theorem orderedLargerDeterminantOverlapPolynomialEvaluation_first
    (z : A ⊗[R] H[R,F[D,E]]) : (q) ((s₁) z) = (α₁) (Eval[R,A,F[D,E]] z) := by
  let ev := orderedNestedLargerDeterminantDirectImagePolynomialEvaluation K k (v)
  change (γ).hom (ev.app (V) ((s₁) z)) = _
  exact (congrArg (γ).hom
    (orderedNestedOverlapDeterminantGenerator_first_polynomialEvaluation K k D E (v) D' E' z)).trans
      (orderedNestedOverlapAlgebraGenerator_first_eval K k D E D' E' _)

/-- The common polynomial test on the second native generators. -/
theorem orderedLargerDeterminantOverlapPolynomialEvaluation_second
    (z : A' ⊗[R'] H[R',F[D',E']]) : (q) ((s₂) z) = (β) ((α₂) (Eval[R',A',F[D',E']] z)) := by
  let ev := orderedNestedLargerDeterminantDirectImagePolynomialEvaluation K k (v)
  change (γ).hom (ev.app (V) ((s₂) z)) = _
  exact (congrArg (γ).hom
    (orderedNestedOverlapDeterminantGenerator_second_polynomialEvaluation K k D E (v) D' E' z)).trans
      (orderedNestedOverlapAlgebraGenerator_second_eval K k D E D' E' _)

private theorem orderedLargerDeterminantOverlapPolynomialEvaluation_injective : Function.Injective (q) :=
  (ConcreteCategory.bijective_of_isIso (γ).hom).injective.comp
    (orderedNestedLargerDeterminantDirectImagePolynomialEvaluation_app_injective K k D E (V) inf_le_left)

variable (H₁ : ModuleCat.{u} (nestedChartOverlapRing K D E D' E'))

/-- The native first determinant coordinate is characterized by its
evaluation on the larger Ferrers polynomial wedge. -/
theorem orderedLargerDeterminantOverlapFirstCoordinate_eq_of_polynomialEvaluation
    (e₁ : (G).val.obj (op V) ≅ (res).obj (N₁)) (v₁ : H₁ →ₗ[T] T)
    (h₁ : ∀ z : A ⊗[R] H[R,F[D,E]],
      affineDeterminantTensorFunctional T B₁ H₁ v₁ (e₁.hom ((s₁) z)) =
        (α₁) (Eval[R,A,F[D,E]] z))
    (x : (G).val.obj (op V)) (y : (res).obj (N₁))
    (hy : affineDeterminantTensorFunctional T B₁ H₁ v₁ y = (q) x) : e₁.hom x = y := by
  let f₀ : (N₁) ⟶ (B₁T) := affineDeterminantTensorFunctional T B₁ H₁ v₁
  let f : (res).obj (N₁) ⟶ (res).obj (B₁T) :=
    (res).map («X» := N₁) («Y» := B₁T) f₀
  have hGen (z : A ⊗[R] H[R,F[D,E]]) : f (e₁.hom ((s₁) z)) = (q) ((s₁) z) :=
    (h₁ z).trans (orderedLargerDeterminantOverlapPolynomialEvaluation_first K k D E D' E' z).symm
  exact moduleCoordinate_eq_of_commonEvaluation («S» := S) e₁ f (q) (s₁)
    (orderedNestedOverlapDeterminantGenerator_first_span K k D E D' E') hGen
    (orderedLargerDeterminantOverlapPolynomialEvaluation_injective K k D E D' E') x y hy

end QtSelection.Geometry.MonomialChart.Atlas
