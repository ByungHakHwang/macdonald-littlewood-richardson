import QtSelection.Geometry.Canonical.PolynomialResolutionProjectiveDuality
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersResolvedSections
import QtSelection.Geometry.Cohomology.ChainAugmentationExtension

/-!
# Relative duality from the actual Haiman projective sheaf comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MvPolynomial HomologicalComplex
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical Canonical.ProjectiveSpace Cohomology MonomialChart.Atlas MonomialChart.Representable
open QtSelection.Algebra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An equivalence followed by a module isomorphism keeps an intertwining relation. -/
private theorem trans_toLinearEquiv_intertwines {S : Type u} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module S M] {N N' : ModuleCat.{u} S} (E : M ≃ₗ[S] N) (e : N ≅ N') {τ : N ⟶ N} {μ : N' ⟶ N'}
    {x y : M} (hx : E y = τ (E x)) (h : τ ≫ e.hom = e.hom ≫ μ) :
    (E.trans e.toLinearEquiv) y = μ ((E.trans e.toLinearEquiv) x) := by
  change e.hom (E y) = μ (e.hom (E x))
  rw [hx]
  exact congrArg (fun f : N ⟶ N' ↦ f (E x)) h

set_option quotPrecheck false
set_option maxHeartbeats 2400000

set_option hygiene false
local notation "A" => CoordinateRing K (ferrersWords E)
local notation "D" => (T ⊗[A] reducedOrderedChartRing K E)
local notation "P" => projectiveSpace T (k + 1)
local notation "F" => haimanFerrersProjectiveDirectImage K E T
local notation "π" => projectiveSpaceToSpec T (k + 1)
local notation "Γ₀" => schemeLinearSections (π) ⊤
local notation "Γ₁" => schemeLinearSections ((𝟙 P) ≫ (π)) ⊤
local notation "ρ" => haimanFerrersProjectiveDirectImageAlgebraAction K E T h
local notation "J" => ((k + 1 : ℕ) : ℤ)
local notation "Dₘ" => ModuleCat.of T D
local notation "Tₘ" => ModuleCat.of T T
local notation "H" => (polynomialResolutionTwistDualComplex C).homology J
local notation "H₀" => (polynomialResolutionTwistCochainComplex C).homology 0
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [Nontrivial T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]
  [Flat (Spec.algebraMap (CoordinateRing K (ferrersWords E)) T)]
  (h : StructureComparisonIsIso (orderedNestedFirstToLarge K k))

variable {lower len : ℕ} {M : FiniteGradedModule (polynomialHomogeneousGrade T (Fin ((k + 1) + 1))) lower}
  (C : FiniteGradedFreeResolution M len)
  (a : polynomialResolutionTwistComplex (m := k) C ⟶
    (ChainComplex.single₀ (projectiveSpace T (k + 1)).Modules).obj
      (haimanFerrersProjectiveDirectImage K E T))
  [QuasiIso a]

/-- An equivariant identification of the surviving canonical cohomology
sheaf with the direct image gives the two affine dual computations of the
Haiman induction. -/
theorem haimanFerrersExt_of_equivariantTopDual
    (hLower : (k + 1) + 1 ≤ lower)
    (hConcentrated : ∀ r : ℤ, r ≠ J → IsZero ((polynomialResolutionTwistDualComplex C).homology r))
    (eTop : H ≅ F)
    (hLift : ∀ b : D, ∃ u : polynomialResolutionTwistComplex C ⟶ polynomialResolutionTwistComplex C,
      u ≫ a = a ≫ (ChainComplex.single₀ (P).Modules).map ((ρ) b).asHom ∧
      homologyMap (polynomialResolutionTwistDualMap C u) J ≫ eTop.hom = eTop.hom ≫ ((ρ) b).asHom) :
    (∀ n : ℕ, 0 < n → Subsingleton (Ext Dₘ Tₘ n)) ∧
      ∃ e : Ext Dₘ Tₘ 0 ≃ₗ[T] D,
        ∀ (b : D) (x : Ext Dₘ Tₘ 0),
          e ((Ext.mk₀ (ModuleCat.ofHom (LinearMap.mul T D b))).comp x (by omega)) = b * e x := by
  have h0 (r : ℤ) (hr : r ≠ 0) : IsZero ((polynomialResolutionTwistCochainComplex C).homology r) :=
    isZero_extendNonpositiveAugmentationHomology a r hr
  let γ : (Γ₁) ≅ (Γ₀) := eqToIso (congrArg (fun f : P ⟶ Spec (CommRingCat.of T) ↦
    schemeLinearSections f ⊤) (Category.id_comp (π)))
  let eAug := extendNonpositiveAugmentationHomologyZeroIso a
  let eResolved := haimanFerrersResolvedSectionsIso K E T h eAug
  let eSource := γ.app (H₀) ≪≫ eResolved
  have hAcyc : HasAcyclicLinearGlobalSections ((𝟙 P) ≫ (π)) (H₀) := by
    simpa only [Category.id_comp] using haimanFerrersResolvedSections_acyclic K E T h eAug
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨e⟩ := nonempty_polynomialResolutionProjectiveExtEquiv C hLower h0 hConcentrated Dₘ eSource hAcyc n
    have hz : IsZero (((Γ₁).rightDerived n).obj F) := by
      rw [Category.id_comp]
      exact haimanFerrers_isZero_positiveProjectiveDirectImageLinearDerived K E T h hn
    let : Subsingleton (((Γ₁).rightDerived n).obj H) :=
      ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso (((Γ₁).rightDerived n).mapIso eTop))
    exact e.injective.subsingleton
  · let eDirect := haimanFerrersProjectiveDirectImageLinearSectionsIso K E T h
    let eSection := γ.app F ≪≫ eDirect
    let eTarget := (Γ₁).mapIso eTop ≪≫ eSection
    obtain ⟨eExt, hExt⟩ :=
      exists_polynomialResolutionProjectiveExtZeroEquiv C hLower h0 hConcentrated Dₘ eSource hAcyc
    refine ⟨eExt.trans eTarget.toLinearEquiv, ?_⟩
    intro b x
    obtain ⟨u, hu, huTop⟩ := hLift b
    let μ : Dₘ ⟶ Dₘ := ModuleCat.ofHom (LinearMap.mul T D b)
    let u₀ := homologyMap (polynomialResolutionTwistCochainMap C u) 0
    have hu₀ : u₀ ≫ eAug.hom = eAug.hom ≫ ((ρ) b).asHom :=
      extendNonpositiveAugmentationHomologyZeroIso_naturality a a u ((ρ) b).asHom hu
    have hb₀ : (Γ₀).map (homologyMap (polynomialResolutionTwistCochainMap C u) 0) ≫ eResolved.hom =
        eResolved.hom ≫ μ := haimanFerrersResolvedSectionsIso_mul K E T h eAug b u₀ hu₀
    have hb : (Γ₁).map (homologyMap (polynomialResolutionTwistCochainMap C u) 0) ≫ eSource.hom =
        eSource.hom ≫ μ := by
      exact ((CommSq.mk (γ.hom.naturality _)).vert_comp (CommSq.mk hb₀)).w
    have hSection₀ : (Γ₀).map ((ρ) b).asHom ≫ eDirect.hom = eDirect.hom ≫ μ := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact haimanFerrersProjectiveDirectImageLinearSectionsIso_mul K E T h b
    have hSection : (Γ₁).map ((ρ) b).asHom ≫ eSection.hom = eSection.hom ≫ μ := by
      exact ((CommSq.mk (γ.hom.naturality _)).vert_comp (CommSq.mk hSection₀)).w
    have huΓ := (Γ₁).congr_map huTop
    rw [Functor.map_comp, Functor.map_comp] at huΓ
    have hTarget : (Γ₁).map (homologyMap (polynomialResolutionTwistDualMap C u) J) ≫ eTarget.hom =
        eTarget.hom ≫ μ := by
      exact ((CommSq.mk huΓ).vert_comp (CommSq.mk hSection)).w
    have hE := trans_toLinearEquiv_intertwines (μ := μ) eExt eTarget (hExt u μ hb x) hTarget
    exact hE

end QtSelection.Geometry.Character
