import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantNativeSections
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapAlgebraGenerators
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapDeterminantGenerators

/-!
# Polynomial evaluations of the actual overlap determinant generators
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3600
set_option maxHeartbeats 1700000

private theorem orderedOverlapPushforwardUnit_transport {X Y : Scheme.{u}} (π : Y ⟶ X)
    {V V' : X.Opens} (h : V = V')
    (x : Γ((Scheme.Modules.pushforward π).obj (SheafOfModules.unit Y.ringCatSheaf), V')) :
    ((Scheme.Modules.pushforward π).obj (SheafOfModules.unit Y.ringCatSheaf)).presheaf.map
        (eqToHom h).op x =
      Y.presheaf.map (eqToHom (congrArg (fun U ↦ π ⁻¹ᵁ U) h)).op x := by
  subst V'
  simp

private theorem orderedOverlapModuleMap_transport {X : Scheme.{u}} {M P : X.Modules} (a : M ⟶ P)
    {V V' : X.Opens} (h : V = V') (x : Γ(M, V')) :
    a.app V (M.presheaf.map (eqToHom h).op x) =
      P.presheaf.map (eqToHom h).op (a.app V' x) := by
  subst V'
  simp

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R[" D "," E "]" => nestedChartRing K D E
local notation "A[" D "," E "]" => nestedOrderedChartTensorRing K D E
local notation "F[" D "," E "]" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  (orderedNestedTensorChartBasePoint K k D E ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "L[" D "," E "]" => ⋀[R[D,E]]^((k + 1) + 1) (Plane («R» := R[D,E]) ⧸ (F[D,E]).ideal)
local notation "H[" D "," E "]" => ModuleCat.of (R[D,E]) (Module.Dual (R[D,E]) (L[D,E]))
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "p" => orderedNestedFirstToNested K k
local notation "P" => (Scheme.Modules.pushforward p).obj (SheafOfModules.unit (Z).ringCatSheaf)
local notation "j[" D "," E "]" => nestedChartToGlobal K D E hn hm
local notation "w[" D "," E "]" => exteriorPower.ιMulti (R[D,E]) ((k + 1) + 1) (fun i ↦
  Ideal.Quotient.mk (F[D,E]).ideal (MvPolynomial.map (algebraMap K (R[D,E])) (v i)))
local notation "f[" D "," E "]" => LinearMap.liftBaseChange (A[D,E])
  ((Algebra.linearMap (R[D,E]) (A[D,E])).comp (Module.Dual.eval (R[D,E]) (L[D,E]) (w[D,E])))
local notation "ev" => orderedNestedLargerDeterminantDirectImagePolynomialEvaluation K k v
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

variable (v : Fin ((k + 1) + 1) → Plane («R» := K))

/-- The actual polynomial evaluation sends each local native determinant
section to the coefficient section given by the scalar-extended functional. -/
theorem orderedCanonicalDualChartDeterminantGenerator_polynomialEvaluation
    (U : (Spec (CommRingCat.of (R[D,E]))).Opens) (z : (A[D,E]) ⊗[R[D,E]] (H[D,E])) :
    (ev).app (j[D,E] ''ᵁ U) (orderedCanonicalDualChartDeterminantGenerator K k D E U z) =
      orderedCanonicalDualChartAlgebraGenerator K k D E U ((f[D,E]) z) := by
  let R₀ := R[D,E]
  let A₀ := A[D,E]
  let a := orderedNestedTensorChartPushforwardUnitIso K k D E
  let s := affinePushforwardUnitIsoTilde R₀ A₀
  let x := (f[D,E]) z
  let x₀ := s.inv.app U (tilde.toOpen (ModuleCat.of R₀ A₀) U x)
  let y := (ev).app (j[D,E] ''ᵁ U) (orderedCanonicalDualChartDeterminantGenerator K k D E U z)
  have h₁ := orderedCanonicalDualTargetChartCoordinates_app_native_polynomialEvaluation K k D E v U z
  have h₂ := affinePushforwardUnitIsoTilde_inv_toOpen R₀ A₀ U x
  have h : a.hom.app U y = x₀ := h₁.trans h₂.symm
  change y = a.inv.app U x₀
  have hInv : a.inv.app U (a.hom.app U y) = y := congr($(a.hom_inv_id).app U y)
  exact hInv.symm.trans (congrArg (a.inv.app U) h)

private theorem orderedOverlapDeterminantGenerator_polynomialEvaluation_of_image
    (V : (N).Opens) (U : (Spec (CommRingCat.of (R[D,E]))).Opens) (h : j[D,E] ''ᵁ U = V)
    (z : (A[D,E]) ⊗[R[D,E]] (H[D,E])) :
    (ev).app V ((G).presheaf.map (eqToHom h.symm).op (orderedCanonicalDualChartDeterminantGenerator K k D E U z)) =
      (Z).presheaf.map (eqToHom (congrArg (fun W ↦ p ⁻¹ᵁ W) h.symm)).op
        (orderedCanonicalDualChartAlgebraGenerator K k D E U ((f[D,E]) z)) := by
  exact (orderedOverlapModuleMap_transport (ev) h.symm _).trans
    ((congrArg (fun y ↦ (P).presheaf.map (eqToHom h.symm).op y)
      (orderedCanonicalDualChartDeterminantGenerator_polynomialEvaluation K k D E v U z)).trans
      (orderedOverlapPushforwardUnit_transport p h.symm _))

variable (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))

local notation "V" => (j[D,E]).opensRange ⊓ (j[D',E']).opensRange

/-- Polynomial evaluation on the actual first native determinant
generator equals the actual corresponding first algebra generator. -/
theorem orderedNestedOverlapDeterminantGenerator_first_polynomialEvaluation
    (z : (A[D,E]) ⊗[R[D,E]] (H[D,E])) :
    (ev).app (V) (orderedNestedOverlapDeterminantGenerator_first K k D E D' E' z) =
      orderedNestedOverlapAlgebraGenerator_first K k D E D' E' ((f[D,E]) z) := by
  have h : j[D,E] ''ᵁ j[D,E] ⁻¹ᵁ (V) = (V) :=
    ((j[D,E]).image_preimage_eq_opensRange_inf (V)).trans (inf_eq_right.mpr inf_le_left)
  exact orderedOverlapDeterminantGenerator_polynomialEvaluation_of_image K k D E v (V) _ h z

/-- Polynomial evaluation on the actual second native determinant
generator equals the actual corresponding second algebra generator. -/
theorem orderedNestedOverlapDeterminantGenerator_second_polynomialEvaluation
    (z : (A[D',E']) ⊗[R[D',E']] (H[D',E'])) :
    (ev).app (V) (orderedNestedOverlapDeterminantGenerator_second K k D E D' E' z) =
      orderedNestedOverlapAlgebraGenerator_second K k D E D' E' ((f[D',E']) z) := by
  have h : j[D',E'] ''ᵁ j[D',E'] ⁻¹ᵁ (V) = (V) :=
    ((j[D',E']).image_preimage_eq_opensRange_inf (V)).trans (inf_eq_right.mpr inf_le_right)
  exact orderedOverlapDeterminantGenerator_polynomialEvaluation_of_image K k D' E' v (V) _ h z

end QtSelection.Geometry.MonomialChart.Atlas
