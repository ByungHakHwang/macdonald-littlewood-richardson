import QtSelection.Geometry.Canonical.AffinePushforwardFiniteProjective
import QtSelection.Geometry.Canonical.ClosedImmersionAffineTopDualData
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistAffineRefinement
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomQuasicoherent
import QtSelection.Geometry.Character.HaimanFerrersAbsoluteCanonicalLine
import QtSelection.Geometry.Character.HaimanFerrersAffineDualNeighborhood

/-!
# Adjunction data for the actual localized Haiman projective immersion
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite MvPolynomial

namespace QtSelection.Geometry.Character

open Canonical Canonical.ProjectiveSpace Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section

set_option quotPrecheck false
set_option maxHeartbeats 1800000

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {k : ℕ}
  (E : FerrersIndex.{u} ((k + 1) + 1)) (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsPrime]

local notation "T" => Localization.AtPrime p
local notation "N" => haimanFerrersOrdinary K E T
local notation "Y" => haimanFerrersOrdered K E T
local notation "P" => projectiveSpace T (k + 1)
local notation "i" => haimanFerrersOrdinaryToProjective K E T
local notation "q" => haimanFerrersToOrdinary K E T
local notation "π" => projectiveSpaceToSpec T (k + 1)
local notation "πK" => (π) ≫ Spec.algebraMap K T
local notation "G" => (Scheme.Modules.pushforward (q)).obj (SheafOfModules.unit (Y).ringCatSheaf)
local notation "s" => (2 * ((k + 1) + 1))
local notation "Wr" => relativeExteriorCotangentSheaf T (π) (k + 1)
local notation "Wa" => relativeExteriorCotangentSheaf K (πK) (k + 1 + s)
local notation "Q" => relativeExteriorCotangentSheaf K ((i) ≫ (πK)) s

/-- Identify the relative projective canonical line with the absolute
ambient volume in the degree order used by closed-immersion adjunction. -/
def haimanFerrersProjectiveAdjunctionCanonicalIso : (Wr) ≅ (Wa) :=
  haimanFerrersProjectiveCanonicalRelativeToAbsoluteIso K E p ≪≫
    eqToIso (congrArg (relativeExteriorCotangentSheaf K (πK)) (Nat.add_comm s (k + 1)))

variable [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The finite free frames in the actual source identify internal Hom
evaluation with the native linear maps on its stalks. -/
theorem haimanFerrersOrderedCanonicalDualStalkEval_bijective (y : N) :
    Function.Bijective (schemeModuleInternalHomStalkEval (G) (Q) y) := by
  let O := SheafOfModules.unit (Y).ringCatSheaf
  let : O.IsQuasicoherent := structureUnit_isQuasicoherent (Y)
  let : (G).IsQuasicoherent := isQuasicoherent_affinePushforward (q) O
  let : (Q).IsQuasicoherent := relativeExteriorCotangent_isQuasicoherent ((i) ≫ (πK)) s
  obtain ⟨_, U, hy, hU, _, _, _, _, _, l, ⟨b⟩⟩ := haimanFerrersProjective_exists_affineDualFrames K E p y
  let V := (i) ⁻¹ᵁ U
  let hV := hU.preimage (i)
  let R := Γ(N, V)
  let A := ModuleCat.of R Γ(G, V)
  let B := ModuleCat.of R Γ(Q, V)
  let x := hV.primeIdealOf ⟨y, hy⟩
  have hx : hV.fromSpec x = y := hV.fromSpec_primeIdealOf ⟨y, hy⟩
  let : Module.Free R A := Module.Free.of_basis b
  let : Module.Finite R A := Module.Finite.of_basis b
  have he := schemeModuleInternalHomStalkEval_bijective_of_affineFree hV.fromSpec A B
    (quasicoherentRestrictFromSpecIsoTildeSections (G) hV)
    (quasicoherentRestrictFromSpecIsoTildeSections (Q) hV) x
  rwa [hx] at he

/-- Every point of the closed source has an actual affine adjunction chart
inside one of the standard projective twisting opens. -/
theorem haimanFerrersProjective_exists_affineTopDualData (y : N) :
    ∃ (j : ULift.{u} (Fin ((k + 1) + 1))) (U : (P).Opens), (i) y ∈ U ∧ U ≤ twistingCover T (k + 1) j ∧
      Nonempty (ClosedImmersionAffineTopDualData K (i) (πK) (G) U k s) := by
  obtain ⟨j, U, hy, hU, hUj, hAmbient, hSource, ⟨a, ha, hReg⟩, ⟨b⟩, l, ⟨c⟩⟩ :=
    haimanFerrersProjective_exists_affineDualFrames K E p y
  let R := Γ(P, U)
  let V := (i) ⁻¹ᵁ U
  let : Algebra K R := ((affineBaseSections K (πK)).app (op U)).hom.toAlgebra
  let : Algebra K Γ(N, V) := ((affineBaseSections K ((i) ≫ (πK))).app (op V)).hom.toAlgebra
  let F : (P).Modules ⥤ ModuleCat.{u} R := SheafOfModules.evaluation (P).ringCatSheaf (op U)
  let e := haimanFerrersProjectiveAdjunctionCanonicalIso K E p
  let eSections : ModuleCat.of R Γ(Wr, U) ≅ ModuleCat.of R Γ(Wa, U) := F.mapIso e
  let frame : Γ(Wa, U) ≃ₗ[R] R :=
    eSections.toLinearEquiv.symm.trans (projectiveCanonicalLineSubopenSectionEquiv T k j hUj).symm
  refine ⟨j, U, hy, hUj, ⟨{
    affine := hU
    equations := a
    equations_generate := ha
    equations_regular := hReg
    ambientSmooth := RingHom.formallySmooth_algebraMap.mp hAmbient
    sourceSmooth := RingHom.formallySmooth_algebraMap.mp hSource
    index := ULift.{u} (Fin l)
    indexFintype := inferInstance
    moduleBasis := c.reindex Equiv.ulift.symm
    cotangentBasis := b
    frame := frame }⟩⟩

end

end QtSelection.Geometry.Character
