import QtSelection.Geometry.Character.OrderedMatchingSignScale
import QtSelection.Geometry.Punctual.OrderedMatchingStalkFrame

/-!
# The geometric torus on the framed local matching sign module
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u v w

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Character

set_option quotPrecheck false
set_option hygiene false
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "U" => A ⊗[R] B
local notation "I" => orderedChartMatchingIdeal K D E L R
local notation "JΓ" => graphClosureChartIdeal K D E L R hn hm h
local notation "T" => Localization.AtPrime p.asIdeal
local notation "A₁" => orderedChartFiberRing K D T
local notation "B₁" => orderedChartFiberRing K E T
local notation "U₁" => A₁ ⊗[T] B₁
local notation "I₁" => orderedChartMatchingIdeal K D E L T
local notation "J" => Ideal.map (algebraMap R T) (graphClosureChartIdeal K D E L R hn hm h)
local notation "Stalk" => orderedMatchingChartPushforwardStalk K D E L R hn hm h p
local notation "eSt" => orderedMatchingChartPushforwardStalkAlgEquiv K D E L R hn hm h p
local notation "W" => orderedChartMatchingQuotientSignSpace K D E L T hn hm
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
variable (p : PrimeSpectrum R)

local instance weightedFrameLocRing : CommRing U₁ :=
  @Algebra.TensorProduct.instCommRing T A₁ B₁ inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance weightedFrameLocAlgebra : Algebra T U₁ :=
  Algebra.TensorProduct.leftAlgebra (R := T) (S := T) («A» := A₁) («B» := B₁)
local instance weightedFrameStalkAlgebra : Algebra T Stalk :=
  orderedMatchingChartPushforwardStalkAlgebra K D E L R hn hm h p

omit [IsAlgClosed K] in
set_option maxHeartbeats 2600000 in
/-- The tensor alternation presentation gives the matching stalk sign line
a determinant generator of the actual torus weight. -/
theorem graphClosureChartStalk_exists_weightedSignFrame_of_tensorAlternates
    (f : reducedOrderedChartRing K D →ₗ[D₀] D₀) (g : reducedOrderedChartRing K E →ₗ[E₀] E₀)
    (hf : f.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (hg : g.comp (orderedChartTautologicalQuotientAlgHom K E hm).toLinearMap = orderedChartAlternate K E)
    (hJ : JΓ = SignIdeal.projectedIdeal (R := R) («A» := U)
      (SignIdeal.tensorProjection (Module.Dual.baseChange R f) (Module.Dual.baseChange R g)) I)
    (a b : Kˣ) (σ : T →+* T)
    (h₁ : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) T) =
      (algebraMap (CoordinateRing K (ferrersWords D)) T).comp (chartScale K (ferrersWords D) a b).toRingHom)
    (h₂ : σ.comp (algebraMap (CoordinateRing K (ferrersWords E)) T) =
      (algebraMap (CoordinateRing K (ferrersWords E)) T).comp (chartScale K (ferrersWords E) a b).toRingHom)
    (h₃ : σ.comp (algebraMap (CoordinateRing K (ferrersWords L)) T) =
      (algebraMap (CoordinateRing K (ferrersWords L)) T).comp (chartScale K (ferrersWords L) a b).toRingHom) :
    let g := orderedChartMatchingQuotientSignScale K D E L T a b σ hn hm
      (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
    ∃ i : ModuleCat.of T W ≅ ModuleCat.of T (T ⧸ J),
      g (i.inv (1 : T ⧸ J)) =
        (algebraMap K T (orderedMatchingDeterminantWeight K D E a b)) • i.inv (1 : T ⧸ J) := by
  obtain ⟨u, hu, e, he⟩ := graphClosureChartStalk_exists_framedSignEquiv_of_tensorAlternates K D E L R hn hm h p
    f g hf hg hJ
  let eS := (eSt).symm.toLinearEquiv.ofSubmodules
    (orderedChartMatchingQuotientSignSpace K D E L T hn hm)
    (orderedMatchingChartPushforwardStalkSignSpace K D E L R hn hm h p)
    (Submodule.map_equiv_eq_comap_symm (eSt).symm.toLinearEquiv _)
  let i := (e.trans eS.symm).symm.toModuleIso
  let sQ := orderedChartMatchingQuotientScaleOver K D E L T a b σ
    (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
  let v := (↑u⁻¹ : T) • Ideal.Quotient.mk I₁
    (orderedChartBaseChangeSignVector K D hn T ⊗ₜ[T] orderedChartBaseChangeSignVector K E hm T)
  have hv : (i.inv (1 : T ⧸ J) : U₁ ⧸ I₁) = v := by
    change (eSt) (e 1 : Stalk) = v
    rw [he, map_smul, AlgEquiv.apply_symm_apply]
  refine ⟨i, ?_⟩
  apply Subtype.ext
  change sQ (i.inv (1 : T ⧸ J) : U₁ ⧸ I₁) =
    (algebraMap K T (orderedMatchingDeterminantWeight K D E a b)) • (i.inv (1 : T ⧸ J) : U₁ ⧸ I₁)
  rw [hv]
  exact orderedChartMatchingQuotientScaleOver_normalizedDeterminant K D E L T a b σ hn hm
    (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) u hu

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)]

set_option maxHeartbeats 2600000 in
/-- Flatness and the punctual socle condition give the determinant-weighted native matching
stalk sign line on an arbitrary affine Hilbert chart. -/
theorem graphClosureChartStalk_exists_weightedSignFrame_of_flat_of_socle
    (cOpen : IsOpenImmersion c) (hSocle : punctualOrderedFiberSocleOne K)
    (a b : Kˣ) (σ : T →+* T)
    (h₁ : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) T) =
      (algebraMap (CoordinateRing K (ferrersWords D)) T).comp (chartScale K (ferrersWords D) a b).toRingHom)
    (h₂ : σ.comp (algebraMap (CoordinateRing K (ferrersWords E)) T) =
      (algebraMap (CoordinateRing K (ferrersWords E)) T).comp (chartScale K (ferrersWords E) a b).toRingHom)
    (h₃ : σ.comp (algebraMap (CoordinateRing K (ferrersWords L)) T) =
      (algebraMap (CoordinateRing K (ferrersWords L)) T).comp (chartScale K (ferrersWords L) a b).toRingHom) :
    let g := orderedChartMatchingQuotientSignScale K D E L T a b σ hn hm
      (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
    ∃ i : ModuleCat.of T W ≅ ModuleCat.of T (T ⧸ J),
      g (i.inv (1 : T ⧸ J)) =
        (algebraMap K T (orderedMatchingDeterminantWeight K D E a b)) • i.inv (1 : T ⧸ J) := by
  obtain ⟨f, g, hf, hg, hJ⟩ := graphClosureChartIdeal_exists_tensorAlternation_of_flat_of_socle K D E L R hn hm h
    cOpen hSocle
  exact graphClosureChartStalk_exists_weightedSignFrame_of_tensorAlternates K D E L R hn hm h p
    f g hf hg hJ a b σ h₁ h₂ h₃

end QtSelection.Geometry.MonomialChart.Atlas
