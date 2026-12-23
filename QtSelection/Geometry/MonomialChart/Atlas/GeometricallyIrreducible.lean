import QtSelection.Geometry.MonomialChart.Atlas.BaseChange
import QtSelection.Geometry.MonomialChart.Atlas.PlaneIntegral
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Geometric irreducibility of the plane Hilbert scheme
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

variable (K : Type u) [Field K] [CharZero K]

/-- Irreducibility over an arbitrary characteristic-zero field by descent
from its algebraic closure. -/
theorem ferrersScheme_irreducibleOverField {n : ℕ} (hn : 0 < n) :
    IrreducibleSpace (ferrersScheme K hn) := by
  let L := AlgebraicClosure K
  let hBase : Surjective (Spec.algebraMap K L) := by
    constructor
    intro x
    exact ⟨⟨⊥, Ideal.isPrime_bot⟩, Subsingleton.elim _ _⟩
  let hSource : IrreducibleSpace (ferrersScheme L hn) := inferInstance
  let hProjection : Surjective (ferrersCoefficientMap K L hn) := by
    unfold ferrersCoefficientMap
    infer_instance
  exact Function.Surjective.irreducibleSpace (ferrersCoefficientMap K L hn).continuous
    (ferrersCoefficientMap K L hn).surjective

/-- The structural morphism has irreducible fibres after every field extension. -/
instance ferrersToBase_geometricallyIrreducible {n : ℕ} (hn : 0 < n) :
    GeometricallyIrreducible (ferrersToBase K hn) := by
  constructor
  apply (geometrically_iff_of_commRing (P := fun X : Scheme.{u} ↦ IrreducibleSpace X)
    (f := ferrersToBase K hn)).mpr
  intro L _ _ Y l r hY
  let hChar : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let hSource : IrreducibleSpace (ferrersScheme L hn) := ferrersScheme_irreducibleOverField L hn
  let e := ferrersSchemeBaseChangeIso K L hn ≪≫ hY.isoPullback.symm
  exact Function.Surjective.irreducibleSpace e.hom.continuous e.hom.homeomorph.surjective

end QtSelection.Geometry.MonomialChart.Atlas
