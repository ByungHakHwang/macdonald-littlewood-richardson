import QtSelection.Geometry.Character.OrderedMatchingSignScale
import QtSelection.Geometry.Punctual.ProjectiveMatchingGraphClosure

/-!
# The determinant-weighted sign module on an affine matching chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Character

set_option quotPrecheck false
set_option hygiene false
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
local notation "I" => orderedChartMatchingIdeal K D E L R
local notation "J" => graphClosureChartIdeal K D E L R hn hm h
local notation "W" => orderedChartMatchingQuotientSignSpace K D E L R hn hm
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local instance affineWeightedFrameInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance affineWeightedFrameInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)]

/-- The sign module of the affine matching chart is the graph quotient
with a generator of the product determinant's actual torus weight. -/
theorem graphClosureChart_exists_weightedSignFrame_of_flat_of_socle
    (cOpen : IsOpenImmersion c) (hSocle : punctualOrderedFiberSocleOne K)
    (a b : Kˣ) (σ : R →+* R)
    (h₁ : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
      (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom)
    (h₂ : σ.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
      (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a b).toRingHom)
    (h₃ : σ.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
      (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom) :
    let g := orderedChartMatchingQuotientSignScale K D E L R a b σ hn hm
      (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
    ∃ i : ModuleCat.of R W ≅ ModuleCat.of R (R ⧸ J),
      g (i.inv (1 : R ⧸ J)) =
        (algebraMap K R (orderedMatchingDeterminantWeight K D E a b)) • i.inv (1 : R ⧸ J) := by
  obtain ⟨f, g, hf, hg, hJ⟩ := graphClosureChartIdeal_exists_tensorAlternation_of_flat_of_socle K D E L R hn hm h
    cOpen hSocle
  obtain ⟨u, hu, e, he⟩ := orderedChartMatchingQuotient_exists_framedSignEquiv K D E L R hn hm f g hf hg
  let eΓ := Ideal.quotientEquivAlgOfEq R hJ
  let eW := eΓ.toLinearEquiv.trans e
  let sQ := orderedChartMatchingQuotientScaleOver K D E L R a b σ
    (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
  let v := (↑u⁻¹ : R) • Ideal.Quotient.mk I
    (orderedChartBaseChangeSignVector K D hn R ⊗ₜ[R] orderedChartBaseChangeSignVector K E hm R)
  have hv : (eW 1 : U ⧸ I) = v := by
    change (e (eΓ 1) : U ⧸ I) = _
    rw [map_one]
    exact he
  refine ⟨eW.symm.toModuleIso, ?_⟩
  apply Subtype.ext
  change sQ (eW 1 : U ⧸ I) =
    (algebraMap K R (orderedMatchingDeterminantWeight K D E a b)) • (eW 1 : U ⧸ I)
  rw [hv]
  exact orderedChartMatchingQuotientScaleOver_normalizedDeterminant K D E L R a b σ hn hm
    (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) u hu

end QtSelection.Geometry.MonomialChart.Atlas
