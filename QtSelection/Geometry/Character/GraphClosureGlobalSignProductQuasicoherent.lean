import QtSelection.Geometry.Canonical.SchemeModulePullbackQuasicoherent

/-!
# Quasicoherence on affine subopens of a pullback

An affine open of the source suffices for the local pullback comparison
when its image is contained in an affine open of the target.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u v


/-- The pullback restricted to the spectrum of an affine subopen is quasicoherent. -/
theorem schemeModulePullback_restrictFromSpec_isQuasicoherent {X Y : Scheme.{u}}
    (f : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hLE : V ≤ f ⁻¹ᵁ U) :
    (((Scheme.Modules.pullback f).obj M).restrict hV.fromSpec).IsQuasicoherent := by
  let A := Spec Γ(Y, V)
  let j : A ⟶ Y := hV.fromSpec
  let g : A ⟶ X := j ≫ f
  have hImage : j ''ᵁ (⊤ : A.Opens) ≤ f ⁻¹ᵁ U :=
    ((j.image_top_eq_opensRange).trans hV.opensRange_fromSpec).le.trans hLE
  have hTop : g ⁻¹ᵁ U = ⊤ := top_unique (by
    change ⊤ ≤ (j ≫ f) ⁻¹ᵁ U
    rw [Scheme.Hom.comp_preimage, ← j.preimage_image_eq (⊤ : A.Opens)]
    exact j.preimage_mono hImage)
  have hCover : IsOpenCover (fun _ : Unit ↦ g ⁻¹ᵁ U) :=
    IsOpenCover.mk (by rw [iSup_const, hTop])
  have hgV : IsAffineOpen (g ⁻¹ᵁ U) := hTop.symm ▸ isAffineOpen_top A
  have hg : ((Scheme.Modules.pullback g).obj M).IsQuasicoherent :=
    schemeModulePullback_isQuasicoherent_of_affineCover g M (fun _ : Unit ↦ U)
      hCover (fun _ ↦ hU) (fun _ ↦ hgV)
  let e : (((Scheme.Modules.pullback f).obj M).restrict j) ≅
      (Scheme.Modules.pullback g).obj M :=
    (Scheme.Modules.restrictFunctorIsoPullback j).app ((Scheme.Modules.pullback f).obj M) ≪≫
      (Scheme.Modules.pullbackComp j f).app M
  exact (SheafOfModules.isQuasicoherent A.ringCatSheaf).prop_of_iso e.symm hg

/-- Affine subopens covering the source, each mapping into an affine open,
give quasicoherence of the actual pullback. -/
theorem schemeModulePullback_isQuasicoherent_of_affineSubopenCover {X Y : Scheme.{u}}
    (f : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent] {ι : Type v}
    (U : ι → X.Opens) (V : ι → Y.Opens) (hCover : IsOpenCover V)
    (hU : ∀ i, IsAffineOpen (U i)) (hV : ∀ i, IsAffineOpen (V i))
    (hLE : ∀ i, V i ≤ f ⁻¹ᵁ U i) : ((Scheme.Modules.pullback f).obj M).IsQuasicoherent :=
  schemeModuleIsQuasicoherent_of_affineSpecCover _ V hCover hV fun i ↦
    schemeModulePullback_restrictFromSpec_isQuasicoherent f M (hU i) (hV i) (hLE i)

end QtSelection.Geometry.Canonical
