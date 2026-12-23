import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualProjective

/-!
# Structure morphism of the projective socle fibre
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open MvPolynomial HomogeneousLocalization

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

section Polynomial

variable {K : Type (max u v)} [CommRing K] {ι : Type v}

local notation "𝒜" => homogeneousSubmodule ι K

/-- Coefficient constants as homogeneous polynomials of degree zero. -/
def projectiveConstantHom : K →+* 𝒜 0 :=
  algebraMap K (𝒜 0)

/-- The structure morphism of the polynomial projective spectrum, with
degree-zero coefficients identified by the inclusion of constants. -/
def polynomialProjectiveToBase : Proj 𝒜 ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (projectiveConstantHom (ι := ι)))

variable [DecidableEq ι]

@[reassoc]
theorem projectiveStandardChartInclusion_overBase (i : ι) :
    projectiveStandardChartInclusion K i ≫ polynomialProjectiveToBase (ι := ι) =
      Spec.algebraMap K (MvPolynomial {j : ι // j ≠ i} K) := by
  let A := MvPolynomial {j : ι // j ≠ i} K
  let e := projectiveDehomogenizationEquiv K i
  let r₀ := fromZeroRingHom 𝒜 (Submonoid.powers (X i : MvPolynomial ι K))
  have he : (e.toRingHom.comp r₀).comp projectiveConstantHom = algebraMap K A := by
    apply RingHom.ext
    intro a
    change e (projectiveChartConstant K i a) = C a
    exact projectiveDehomogenization_constant K i a
  simp only [projectiveStandardChartInclusion, polynomialProjectiveToBase, Category.assoc,
    Proj.awayι_toSpecZero_assoc]
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g : K →+* A ↦ Spec.map (CommRingCat.ofHom g)) he

end Polynomial

variable {K : Type u} [Field K] {ι : Type u} [DecidableEq ι]

variable {n : ℕ} (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K)
variable [Fintype ι] (b : Module.Basis ι K (residualPointSocle G c))

end QtSelection.Geometry.MonomialChart.Atlas
