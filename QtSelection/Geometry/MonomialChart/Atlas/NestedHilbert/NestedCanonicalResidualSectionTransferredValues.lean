import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualKernelCoordinateCongruence

/-!
# Transferring native evaluations of canonical sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable {S T : Type u} [CommRing S] [CommRing T] [Algebra S T] {n : ℕ}

local notation "N" => nestedHilbertScheme S n (n + 1)
local notation "Y" => Spec (CommRingCat.of T)
local notation "π" => nestedHilbertToBase S n (n + 1)
local notation "ω" => nestedHilbertCanonicalSheaf S n
local notation "D" => ⋀[T]^(2 * (n + 1)) (KaehlerDifferential S T)
local notation "ι" => nestedHilbertInclusion S n (n + 1)
local notation "F[" t "]" => nestedHilbertFirstFamily S n (n + 1) ((t) ≫ (ι))
local notation "G[" t "]" => nestedHilbertSecondFamily S n (n + 1) ((t) ≫ (ι))
local notation "h[" t "]" => nestedHilbert_affinePoint_containment S n (t)
local notation "L[" q "]" => AffineFamily.containmentKernel (F[q]) (G[q]) (h[q])

/-- A native functional identified in the second coordinates determines the
functional in the first coordinates through the residual kernel transport. -/
theorem nestedCanonicalResidualSection_eq_of_transferred_values
    {q q' : (Y) ⟶ (N)} [IsOpenImmersion q']
    (hq' : q' ≫ (π) = Spec.algebraMap S T) (hqq' : q = q')
    (E' : (D) ≃ₗ[T] Dual T L[q']) (V : (N).Opens) (hV' : q'.opensRange = V)
    (x : Γ(ω, V)) (f g : Dual T L[q]) (g' : Dual T L[q'])
    (hf : ∀ y, f y = nestedCanonicalResidualAffineSection_rightValue hq' hqq' E' V hV' x y)
    (hg : (nestedCanonicalResidualAffineSectionCoordinates S T q' hq' E').hom
      ((ω).presheaf.map (eqToHom hV').op x) = g')
    (hNative : ∀ y,
      g' (containmentKernelCongr (h[q]) (h[q'])
        (congrArg (fun t : (Y) ⟶ (N) ↦ F[t]) hqq')
        (congrArg (fun t : (Y) ⟶ (N) ↦ G[t]) hqq') y) = g y) :
    f = g := by
  apply LinearMap.ext
  intro y
  exact (hf y).trans ((nestedCanonicalResidualAffineSection_rightValue_eq_of_coordinate
    hq' hqq' E' V hV' x y g' hg).trans (hNative y))

end QtSelection.Geometry.MonomialChart.Atlas
