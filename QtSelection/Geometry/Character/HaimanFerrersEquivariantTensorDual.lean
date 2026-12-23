import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersLocalTensorDual
import QtSelection.Geometry.Character.HaimanFerrersProjectiveEquivariantResolution
import QtSelection.Geometry.Character.HaimanFerrersRegularLocal

/-!
# The localized tensor dual from equivariant projective resolutions
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian MvPolynomial HomologicalComplex
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical Canonical.ProjectiveSpace Cohomology MonomialChart.Atlas MonomialChart.Representable
open QtSelection.Algebra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false
set_option maxHeartbeats 2400000

section Projective

variable {R : Type u} [CommRing R] {m : ℕ}
  (F : Scheme.Modules (projectiveSpace R (m + 1)))
  {D : Type u} (ρ : D → End F)

local notation "Twists" => polynomialResolutionTwistComplex (R := R) (m := m)
local notation "Single" => ChainComplex.single₀ (projectiveSpace R (m + 1)).Modules
local notation "J" => ((m + 1 : ℕ) : ℤ)
local notation "Dual" => polynomialResolutionTwistDualComplex (R := R) (m := m)

private theorem from_equivariantTopDual
    (hRes : ∃ (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) (m + 1 + 1))
      (len : ℕ) (C : FiniteGradedFreeResolution M len) (a : Twists C ⟶ (Single).obj F),
      QuasiIso a ∧ ∀ b : D, ∃ u : Twists C ⟶ Twists C, u ≫ a = a ≫ (Single).map (ρ b).asHom)
    (hTop : ∀ {len : ℕ} {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) (m + 1 + 1)}
      (C : FiniteGradedFreeResolution M len) (a : Twists C ⟶ (Single).obj F) [QuasiIso a],
      ∃ e : (Dual C).homology J ≅ F, ∀ (b : D) (u : Twists C ⟶ Twists C),
        u ≫ a = a ≫ (Single).map (ρ b).asHom →
          homologyMap (polynomialResolutionTwistDualMap (R := R) (m := m) C u) J ≫ e.hom =
            e.hom ≫ (ρ b).asHom) {Q : Prop}
    (hUse : ∀ {len : ℕ} {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) (m + 1 + 1)}
      (C : FiniteGradedFreeResolution M len) (a : Twists C ⟶ (Single).obj F) [QuasiIso a]
      (e : (Dual C).homology J ≅ F),
      (∀ b : D, ∃ u : Twists C ⟶ Twists C, u ≫ a = a ≫ (Single).map (ρ b).asHom ∧
        homologyMap (polynomialResolutionTwistDualMap (R := R) (m := m) C u) J ≫ e.hom =
          e.hom ≫ (ρ b).asHom) → Q) : Q := by
  obtain ⟨M, len, C, a, hQuasi, hLift⟩ := hRes
  obtain ⟨e, he⟩ := @hTop len M C a hQuasi
  refine @hUse len M C a hQuasi e ?_
  intro b
  obtain ⟨u, hu⟩ := hLift b
  exact ⟨u, hu, he b u hu⟩

end Projective

section Coefficients

set_option hygiene false
local notation "F" => haimanFerrersProjectiveDirectImage K E T
local notation "ρ" => haimanFerrersProjectiveDirectImageAlgebraAction K E T h
local notation "Twists" => polynomialResolutionTwistComplex (R := T) (m := k)
local notation "Single" => ChainComplex.single₀ (projectiveSpace T (k + 1)).Modules
local notation "J" => ((k + 1 : ℕ) : ℤ)
local notation "Dual" => polynomialResolutionTwistDualComplex (R := T) (m := k)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]
  [Flat (Spec.algebraMap (CoordinateRing K (ferrersWords E)) T)]
  (h : StructureComparisonIsIso (orderedNestedFirstToLarge K k))

/-- The top dual of every sufficiently negative twist resolution is
identified with the direct image, compatibly with all coefficient lifts.
A structure keeps the declared form of its field, so the instance proofs
in the field match the statements that use it. -/
structure HasHaimanFerrersEquivariantTopDual : Prop where
  /-- The top dual identification commutes with every lift of every coefficient. -/
  topDual : ∀ {len : ℕ}
    {M : FiniteGradedModule (polynomialHomogeneousGrade T (Fin (k + 1 + 1))) (k + 1 + 1)}
    (C : FiniteGradedFreeResolution M len) (a : Twists C ⟶ (Single).obj F) [QuasiIso a],
    ∃ e : (Dual C).homology J ≅ F,
      ∀ (b : T ⊗[CoordinateRing K (ferrersWords E)] reducedOrderedChartRing K E)
        (u : Twists C ⟶ Twists C), u ≫ a = a ≫ (Single).map ((ρ) b).asHom →
          homologyMap (polynomialResolutionTwistDualMap (R := T) (m := k) C u) J ≫ e.hom =
            e.hom ≫ ((ρ) b).asHom

end Coefficients

section AtPrime

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {k : ℕ}
  (E : FerrersIndex.{u} ((k + 1) + 1)) (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsPrime]
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]
  (h : StructureComparisonIsIso (orderedNestedFirstToLarge K k))

local notation "A" => CoordinateRing K (ferrersWords E)
local notation "B" => reducedOrderedChartRing K E
local notation "T" => Localization.AtPrime p

/-- The equivariant projective top dual gives positive Ext vanishing and
the equivariant degree-zero tensor dual at a prime of the Ferrers chart. -/
theorem haimanFerrersLocalTensorDual_of_projectiveTop
    (hTop : HasHaimanFerrersEquivariantTopDual K E (T) h) :
    (∀ n : ℕ, 0 < n → Subsingleton (Ext (primeTensorAlgebraModule A B p) (ModuleCat.of (T) (T)) n)) ∧
      HasEquivariantTensorExtZero A B p := by
  let : IsRegularLocalRing (T) := haimanFerrersCoefficient_isRegularLocalRing K E p
  let : (haimanFerrersProjectiveDirectImage K E (T)).IsQuasicoherent :=
    haimanFerrersProjectiveDirectImage_isQuasicoherent K E (T)
  obtain ⟨M, len, C, _, target, hQuasi, hLift⟩ :=
    exists_haimanFerrersProjectiveEquivariantTwistResolution K E (T) h ((k + 1) + 1)
  refine from_equivariantTopDual (R := T) (m := k) _ _
    ⟨M, len, C, target.chainMap, hQuasi, hLift⟩ hTop.topDual ?_
  intro len M C a ha e hLift
  let : QuasiIso a := ha
  exact haimanFerrersLocalTensorDual_of_equivariantTopDual K E p h
    (lower := (k + 1) + 1) (len := len) (M := M) C a le_rfl e hLift

end AtPrime

end QtSelection.Geometry.Character
