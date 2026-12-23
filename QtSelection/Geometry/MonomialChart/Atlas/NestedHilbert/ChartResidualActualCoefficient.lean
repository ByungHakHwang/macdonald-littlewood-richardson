import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalActualCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualAffineEmbeddedSections

/-!
# Actual residual sections in embedded affine chart coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane PlaneVar)

universe u

set_option quotPrecheck false

section Ferrers

variable (S : Type u) [CommRing S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1)) (hn : 0 < n)

local notation "C" => nestedChartRing S D E
local notation "j" => nestedChartToGlobal S D E hn (Nat.succ_pos n)
local notation "b" => nestedHilbertToBase S n (n + 1)
local notation "idC" => AlgHom.id S C
local notation "m[" f "]" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "pt[" f "]" => m[f] ≫ (j)

variable {T : Type u} [CommRing T] [Algebra S T] (f : nestedChartRing S D E →ₐ[S] T)

/-- The identity coefficient homomorphism gives the original nested chart. -/
theorem nestedResidualIdentityPoint_eq : pt[idC] = (j) := by
  rw [show m[idC] = 𝟙 _ from Spec.map_id (CommRingCat.of C), Category.id_comp]

local instance nestedResidualIdentityPointIsOpenImmersion : IsOpenImmersion (pt[idC]) := by
  rw [nestedResidualIdentityPoint_eq S D E hn]
  infer_instance

/-- An affine coefficient refinement of a nested chart is over the base. -/
theorem nestedResidualRefinement_overBase : pt[f] ≫ (b) = Spec.algebraMap S T := by
  rw [Category.assoc, nestedChartToGlobal_over_base]
  exact spec_algHom_comp_algebraMap f

/-- The coefficient refinement factors through the identity coefficient point. -/
theorem nestedResidualRefinement_factor : pt[f] = m[f] ≫ pt[idC] := by
  rw [nestedResidualIdentityPoint_eq S D E hn]

variable [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))]


end Ferrers

end QtSelection.Geometry.MonomialChart.Atlas
