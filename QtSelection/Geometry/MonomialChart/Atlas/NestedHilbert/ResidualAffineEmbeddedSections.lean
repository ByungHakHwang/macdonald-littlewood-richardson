import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualAffineLinear
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualKernelEqualFamilies

/-!
# Actual residual sections in embedded affine coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane PlaneVar)

universe u

set_option quotPrecheck false

section Embedded

variable (S : Type u) [CommRing S] (n : ℕ)

local notation "N" => nestedHilbertScheme S n (n + 1)
local notation "b" => nestedHilbertToBase S n (n + 1)
local notation "a" => nestedHilbertInclusion S n (n + 1)
local notation "f" => (a) ≫ pullback.fst (hilbertToBase S n) (hilbertToBase S (n + 1))
local notation "g" => (a) ≫ pullback.snd (hilbertToBase S n) (hilbertToBase S (n + 1))
local notation "hi" => nestedSecondUniversalIdeal_le_first S n
local notation "M" => nestedResidualSheaf S n
local notation "F[" j "]" => nestedHilbertFirstFamily S n (n + 1) (j ≫ (a))
local notation "G[" j "]" => nestedHilbertSecondFamily S n (n + 1) (j ≫ (a))
local notation "h[" j "]" => nestedHilbert_affinePoint_containment S n j
local notation "L[" j "]" => AffineFamily.containmentKernel (F[j]) (G[j]) (h[j])
local notation "F'[" j "]" => familyOfAffineHilbertPoint S n (j ≫ (f))
local notation "G'[" j "]" => familyOfAffineHilbertPoint S (n + 1) (j ≫ (g))

variable {R : Type u} [CommRing R]

private theorem embeddedFirstFamily_eq (j : Spec (CommRingCat.of R) ⟶ nestedHilbertScheme S n (n + 1)) :
    F'[j] = F[j] :=
  congrArg (familyOfAffineHilbertPoint S n) (Category.assoc j _ _).symm

private theorem embeddedSecondFamily_eq (j : Spec (CommRingCat.of R) ⟶ nestedHilbertScheme S n (n + 1)) :
    G'[j] = G[j] :=
  congrArg (familyOfAffineHilbertPoint S (n + 1)) (Category.assoc j _ _).symm

set_option hygiene false
local notation "inc[" j ", " hj "]" => hilbertUniversalFamilyAffineContainment_le S (b) (f) (g) (hi) j hj
local notation "D[" j "]" => ModuleCat.restrictScalars (affineSpecOpenCoordinateIso j).hom.hom
local notation "V[" Q ", " j "]" => ModuleCat.of Q (L[j])
set_option hygiene true

variable [Algebra S R] (j : Spec (CommRingCat.of R) ⟶ nestedHilbertScheme S n (n + 1)) [IsOpenImmersion j]
  (hj : j ≫ nestedHilbertToBase S n (n + 1) = Spec.algebraMap S R)

private def embeddedResidualKernelEquiv :
    AffineFamily.containmentKernel (F'[j]) (G'[j]) (inc[j, hj]) ≃ₗ[R] L[j] :=
  containmentKernelCongr (F := F'[j]) (G := G'[j]) (F' := F[j]) (G' := G[j]) (inc[j, hj]) (h[j])
    (embeddedFirstFamily_eq S n j) (embeddedSecondFamily_eq S n j)

/-- The comparison from actual sections to the embedded incidence
kernel, using the two families classified by the affine point. -/
def nestedResidualAffineEmbeddedSectionIso :
    (SheafOfModules.evaluation (N).ringCatSheaf (op j.opensRange)).obj (M) ≅ (D[j]).obj (V[R, j]) :=
  nestedResidualAffineSectionIso S n j hj ≪≫
    (D[j]).mapIso (embeddedResidualKernelEquiv S n j hj).toModuleIso

end Embedded

end QtSelection.Geometry.MonomialChart.Atlas
