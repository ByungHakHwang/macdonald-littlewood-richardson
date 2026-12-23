import QtSelection.Geometry.Canonical.ExtOfPairedDerivedSections
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersProjectiveLinearSections

/-!
# Global sections of an augmented Haiman twist resolution
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem hasAcyclicLinearGlobalSections_of_iso {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) {M N : X.Modules} (e : M ≅ N)
    (h : HasAcyclicLinearGlobalSections f N) : HasAcyclicLinearGlobalSections f M :=
  fun n hn ↦ (h n hn).of_iso (((schemeLinearSections f ⊤).rightDerived n).mapIso e)

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing K (ferrersWords E)
local notation "D" => (T ⊗[A] reducedOrderedChartRing K E)
local notation "π" => projectiveSpaceToSpec T (k + 1)
local notation "Γ₀" => schemeLinearSections (π) ⊤
local notation "ρ" => haimanFerrersProjectiveDirectImageAlgebraAction K E T h
local notation "eΓ" => haimanFerrersProjectiveDirectImageLinearSectionsIso K E T h
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]
  [Flat (Spec.algebraMap (CoordinateRing K (ferrersWords E)) T)]
  (h : StructureComparisonIsIso (orderedNestedFirstToLarge K k))

variable {M : (projectiveSpace T (k + 1)).Modules}
  (e : M ≅ haimanFerrersProjectiveDirectImage K E T)

/-- Degree-zero cohomology of the actual augmentation has the localized
ordered algebra as its base-linear global sections. -/
def haimanFerrersResolvedSectionsIso :=
  (Γ₀).mapIso e ≪≫ (eΓ)

include h e in
/-- The degree-zero cohomology of the resolution is acyclic for derived
global sections by the actual Haiman structure comparison. -/
theorem haimanFerrersResolvedSections_acyclic : HasAcyclicLinearGlobalSections (π) M :=
  hasAcyclicLinearGlobalSections_of_iso (π) e
    (fun _ hn ↦ haimanFerrers_isZero_positiveProjectiveDirectImageLinearDerived K E T h hn)

/-- A chain lift of multiplication on the actual ordered direct image
acts by that multiplication on resolved global sections. -/
theorem haimanFerrersResolvedSectionsIso_mul (b : D)
    (u : M ⟶ M) (hu : u ≫ e.hom = e.hom ≫ ((ρ) b).asHom) :
    (Γ₀).map u ≫ (haimanFerrersResolvedSectionsIso K E T h e).hom =
      (haimanFerrersResolvedSectionsIso K E T h e).hom ≫ ModuleCat.ofHom (LinearMap.mul T D b) := by
  have huΓ := (Γ₀).congr_map hu
  rw [Functor.map_comp, Functor.map_comp] at huΓ
  have hmul : (Γ₀).map ((ρ) b).asHom ≫ (eΓ).hom = (eΓ).hom ≫
      ModuleCat.ofHom (LinearMap.mul T D b) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact haimanFerrersProjectiveDirectImageLinearSectionsIso_mul K E T h b
  exact ((CommSq.mk huΓ).vert_comp (CommSq.mk hmul)).w

end QtSelection.Geometry.Character
