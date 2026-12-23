import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersEquivariantTensorDual
import QtSelection.Geometry.Character.HaimanFerrersInternalHomTwistedDual
import QtSelection.Geometry.Character.HaimanFerrersLocalizedTwistedDualDeterminantAction
import QtSelection.Geometry.Character.HaimanFerrersProjectiveTopDual

/-!
# Multiplication on the top dual in the localized Haiman diagram
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomologicalComplex
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical Canonical.ProjectiveSpace Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section

set_option quotPrecheck false
set_option maxHeartbeats 2000000

set_option hygiene false
local notation "T" => Localization.AtPrime p
local notation "Y" => haimanFerrersOrdered K E T
local notation "P" => projectiveSpace T (k + 1)
local notation "i" => haimanFerrersOrdinaryToProjective K E T
local notation "q" => haimanFerrersToOrdinary K E T
local notation "G" => (Scheme.Modules.pushforward (q)).obj (structureModule (Y))
local notation "I" => Scheme.Modules.pushforward (i)
local notation "F" => haimanFerrersProjectiveDirectImage K E T
local notation "Q" => relativeExteriorCotangentSheaf K ((i) ≫ (projectiveSpaceToSpec T (k + 1) ≫ Spec.algebraMap K T))
  (2 * ((k + 1) + 1))
local notation "ρ" => haimanFerrersProjectiveDirectImageAlgebraAction K E T h
local notation "Z" => orderedNestedFirstScheme K k
local notation "α" => orderedNestedFirstToNested K k
local notation "g" => orderedNestedFirstToLarge K k ≫ isospectralToHilbert K (Nat.succ_pos (k + 1))
local notation "det" => (Scheme.Modules.pullback (g)).obj (hilbertTautologicalDeterminantDualSheaf K ((k + 1) + 1))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {k : ℕ}
  (E : FerrersIndex.{u} ((k + 1) + 1)) (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsPrime]
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]
  (h : StructureComparisonIsIso (orderedNestedFirstToLarge K k))

/-- The localized top dual comparison intertwines all ordered algebra
coefficients once the global ordinary nested determinant comparison
intertwines the ordered functions before localization. -/
theorem haimanFerrersEquivariantTopDual_of_nestedDeterminant
    (eOld : orderedNestedTwistedDualSheaf K k ≅ orderedNestedLargerDeterminantDirectImage K k)
    (hOld : ∀ c : Γ(Z, ⊤), orderedNestedTwistedDualScalar K (k := k) c ≫ eOld.hom =
      eOld.hom ≫ (Scheme.Modules.pushforward (α)).map (schemeModuleGlobalScalar (det) c)) :
    HasHaimanFerrersEquivariantTopDual K E T h := by
  constructor
  intro len M C a _
  let eDet := haimanFerrersLocalizedTwistedDualDeterminantIso K E p.primeCompl eOld
  let eHom := haimanFerrersTwistedDualInternalHomIso K E p
  refine (exists_haimanFerrersProjectiveTopDualIso K E p C a (le_refl _)).elim fun eAdj hAdj ↦ ?_
  let e₂ : (I).obj (schemeModuleInternalHom (G) (Q)) ≅ (F) := (I).mapIso (eHom.symm ≪≫ eDet)
  refine ⟨eAdj ≪≫ e₂, ?_⟩
  intro b u hu
  let c : Γ(Y, ⊤) := (haimanFerrersOrderedGlobalSectionsIso K E T h).hom b
  let φ : (G) ⟶ (G) := (Scheme.Modules.pushforward (q)).map (schemeModuleGlobalScalar (structureModule (Y)) c)
  let ψ : schemeModuleInternalHom (G) (Q) ⟶ schemeModuleInternalHom (G) (Q) :=
    schemeModuleInternalHomPrecomp (N := Q) φ
  have hρ : ((ρ) b).asHom = (I).map φ := haimanFerrersProjectiveDirectImageAlgebraAction_asHom K E T h b
  have hDet := haimanFerrersLocalizedTwistedDualDeterminantIso_scalar_all K E p.primeCompl eOld hOld c
  have hHom := haimanFerrersTwistedDualInternalHomIso_scalar K E p c
  have hOrd : ψ ≫ (eHom.symm ≪≫ eDet).hom = (eHom.symm ≪≫ eDet).hom ≫ φ :=
    ((CommSq.vert_inv (CommSq.mk hHom)).vert_comp (CommSq.mk hDet)).w
  have hProj : (I).map ψ ≫ e₂.hom = e₂.hom ≫ ((ρ) b).asHom := by
    rw [hρ]
    change (I).map ψ ≫ (I).map (eHom.symm ≪≫ eDet).hom =
      (I).map (eHom.symm ≪≫ eDet).hom ≫ (I).map φ
    simpa only [Functor.map_comp] using (I).congr_map hOrd
  have hAug : u ≫ a = a ≫ (ChainComplex.single₀ (P).Modules).map ((I).map φ) :=
    hu.trans (congrArg (fun t ↦ a ≫ (ChainComplex.single₀ (P).Modules).map t) hρ)
  have hTop := hAdj u φ hAug
  exact ((CommSq.mk hTop).vert_comp (CommSq.mk hProj)).w

end

end QtSelection.Geometry.Character
