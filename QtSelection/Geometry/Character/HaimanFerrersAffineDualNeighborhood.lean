import QtSelection.Geometry.Canonical.AffineClosedImmersionFrames
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersAffineFormalSmooth
import QtSelection.Geometry.Character.HaimanFerrersProjectiveRegular

/-!
# Affine neighborhoods for the top dual on the actual Ferrers diagram
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits Opposite
open KaehlerDifferential MvPolynomial RingTheory.Sequence
open Module (Basis)

namespace QtSelection.Geometry.Character

open Canonical Canonical.ProjectiveSpace Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section

set_option quotPrecheck false
set_option maxHeartbeats 2200000

set_option hygiene false
local notation "T" => Localization.AtPrime p
local notation "N" => haimanFerrersOrdinary K E T
local notation "Y" => haimanFerrersOrdered K E T
local notation "P" => projectiveSpace T (k + 1)
local notation "i" => haimanFerrersOrdinaryToProjective K E T
local notation "q" => haimanFerrersToOrdinary K E T
local notation "πT" => projectiveSpaceToSpec T (k + 1)
local notation "π" => (πT) ≫ Spec.algebraMap K T
local notation "G" => (Scheme.Modules.pushforward (q)).obj (SheafOfModules.unit (Y).ringCatSheaf)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {k : ℕ}
  (E : FerrersIndex.{u} ((k + 1) + 1)) (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsPrime]
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The actual localized projective immersion has affine neighborhoods
carrying regular equations, the absolute cotangent frame and a frame of
the ordered structure direct image. -/
theorem haimanFerrersProjective_exists_affineDualFrames (x : N) :
    ∃ (j : ULift.{u} (Fin ((k + 1) + 1))) (W : (P).Opens),
      (i) x ∈ W ∧ IsAffineOpen W ∧ W ≤ twistingCover T (k + 1) j ∧
      ((affineBaseSections K (π)).app (op W)).hom.FormallySmooth ∧
      ((affineBaseSections K ((i) ≫ (π))).app (op ((i) ⁻¹ᵁ W))).hom.FormallySmooth ∧
      (∃ a : Fin (k + 1) → Γ(P, W), Ideal.ofList (List.ofFn a) = RingHom.ker ((i).app W).hom ∧
        IsWeaklyRegular Γ(P, W) (List.ofFn a)) ∧
      let V := (i) ⁻¹ᵁ W
      letI : Algebra K Γ(N, V) := ((affineBaseSections K ((i) ≫ (π))).app (op V)).hom.toAlgebra
      Nonempty (Basis (Fin (2 * ((k + 1) + 1))) Γ(N, V) Ω[Γ(N, V)⁄K]) ∧
        ∃ l : ℕ, Nonempty (Basis (Fin l) Γ(N, V) Γ(G, V)) := by
  let : IsLocallyNoetherian (P) := LocallyOfFiniteType.isLocallyNoetherian (πT)
  let : IsLocallyNoetherian (N) := LocallyOfFiniteType.isLocallyNoetherian (i)
  have hRank : structureStalkCotangentRank ((i) ≫ (π)) x = 2 * ((k + 1) + 1) :=
    (congrArg (fun f ↦ structureStalkCotangentRank f x) (haimanFerrersAffine_absoluteStructure K E p)).trans
      (haimanFerrersOrdinaryAbsStalkKaehler_finrank K E p x)
  -- Elaborate the two lemma applications before `obtain` destructures them.
  have hU₀ := haimanFerrersProjective_exists_affineFormalSmooth K E p x
  obtain ⟨j, U, hx, hU, hUj, hAmbient, hFinite, hSource⟩ := hU₀
  have hEq₀ := haimanFerrersProjective_exists_regularEquations K E p x
  have hW₀ := exists_regularClosedImmersion_affineFrames K (q) (i) (π) hU x hx (k + 1)
    (2 * ((k + 1) + 1)) hEq₀ hRank hAmbient hFinite hSource
  obtain ⟨W, hWU, hxW, hW, hAmb, hSrc, ⟨b, hb, hbGen, hbReg⟩, hDiff, l, ⟨f⟩⟩ := hW₀
  let a (j : Fin (k + 1)) : Γ(P, W) := b[(Fin.cast hb.symm j).val]'(Fin.cast hb.symm j).isLt
  have hList : List.ofFn a = b := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hb.symm
    · intro l hl₁ hl₂
      simp only [List.getElem_ofFn]
      rfl
  refine ⟨j, W, hxW, hW, hWU.trans hUj, hAmb, hSrc, ⟨a, ?_, ?_⟩, hDiff, l, ⟨f⟩⟩
  · exact (congrArg Ideal.ofList hList).trans hbGen
  · exact hList.symm ▸ hbReg

end

end QtSelection.Geometry.Character
