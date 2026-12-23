import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalActualOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalNativeExteriorRestriction
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualAffineEmbeddedSections

/-!
# Actual affine section evaluation of the nested canonical and residual lines
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical NestedCommutator

universe u

set_option backward.isDefEq.respectTransparency false

variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] {n : ℕ}

local notation "X" => nestedHilbertScheme S n (n + 1)
local notation "Y" => Spec (CommRingCat.of T)
local notation "π" => nestedHilbertToBase S n (n + 1)
local notation "ω" => nestedHilbertCanonicalSheaf S n
local notation "L" => nestedResidualSheaf S n
local notation "d" => 2 * (n + 1)
local notation "D" => ⋀[T]^(d) (KaehlerDifferential S T)
local notation "H[" q "]" => nestedChartResidualModuleAt S T q

/-- Evaluate a native canonical comparison on actual sections through
the affine coordinates of the forms, residual vectors and scalars. -/
def nestedCanonicalResidualAffineEvaluation
    (q : Y ⟶ X) [IsOpenImmersion q] (hq : q ≫ (π) = Spec.algebraMap S T)
    (E : (D) ≃ₗ[T] Dual T (H[q])) (x : Γ(ω, q.opensRange)) (y : Γ(L, q.opensRange)) :
    Γ(X, q.opensRange) :=
  (affineSpecOpenCoordinateIso q).inv (E
    ((affineNativeExteriorObjIso S T (d)).hom
      ((affineChartExteriorSectionsIso S (π) q hq (d)).inv x))
    ((nestedResidualAffineEmbeddedSectionIso S n q hq).hom y))

/-- A comparison of the native pairings over the same affine point gives
the same actual evaluation on the ambient open. -/
theorem nestedCanonicalResidualAffineEvaluation_eq_of_affinePoint_eq
    {q q' : Y ⟶ X} [IsOpenImmersion q] [IsOpenImmersion q']
    (hq : q ≫ (π) = Spec.algebraMap S T) (hq' : q' ≫ (π) = Spec.algebraMap S T)
    (he : q = q') (E : (D) ≃ₗ[T] Dual T (H[q])) (E' : (D) ≃ₗ[T] Dual T (H[q']))
    (hE : ∀ z : (D), ∀ v : H[q], E z v =
      E' z ((eqToHom (congrArg (nestedChartResidualModuleAt S T) he)) v))
    (x : Γ(ω, q.opensRange)) (y : Γ(L, q.opensRange)) :
    let hU : q.opensRange = q'.opensRange := by
      subst q'
      rfl
    (X).presheaf.map (eqToHom hU.symm).op (nestedCanonicalResidualAffineEvaluation S T q hq E x y) =
      nestedCanonicalResidualAffineEvaluation S T q' hq' E'
        ((ω).presheaf.map (eqToHom hU.symm).op x) ((L).presheaf.map (eqToHom hU.symm).op y) := by
  subst q'
  dsimp only
  simp only [eqToHom_refl, op_id, ConcreteCategory.id_apply] at hE ⊢
  rw [(X).presheaf.map_id (op q.opensRange), (ω).presheaf.map_id (op q.opensRange),
    (L).presheaf.map_id (op q.opensRange)]
  simp only [ConcreteCategory.id_apply]
  unfold nestedCanonicalResidualAffineEvaluation
  exact congrArg (affineSpecOpenCoordinateIso q).inv (hE _ _)

end QtSelection.Geometry.MonomialChart.Atlas
