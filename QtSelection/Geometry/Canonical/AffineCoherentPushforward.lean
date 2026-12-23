import QtSelection.Upstream.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentAffineLocalization
import QtSelection.Upstream.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal
import QtSelection.Upstream.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeAffineSections
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Affine direct images of quasi-coherent modules

The principal localization clauses on the source transfer to the
actual direct image. For a finite morphism, affine sections are finite
over the target ring by transitivity of finite generation.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Scheme.Modules

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

private theorem isQuasicoherent_spec_of_basicOpenLocalization {A : CommRingCat.{u}}
    (M : (Spec A).Modules)
    (hM : ∀ f : Γ(Spec A, ⊤), BasicOpenLocalization M ⊤ f) :
    M.IsQuasicoherent := by
  rw [isQuasicoherent_iff_isIso_fromTildeΓ, isIso_fromTildeΓ_iff_isLocalizing]
  intro r
  let f := (Scheme.ΓSpecIso A).inv r
  have h₀ (V : (Spec A).Opens) (e : V = (Spec A).basicOpen f) :
      (∀ x : Γ(M, V), ∃ (n : ℕ) (y : Γ(M, ⊤)),
        M.presheaf.map V.leTop.op y = (Spec A).presheaf.map V.leTop.op (f ^ n) • x) ∧
      (∀ y : Γ(M, ⊤), M.presheaf.map V.leTop.op y = 0 → ∃ n : ℕ, f ^ n • y = 0) := by
    subst V
    exact hM f
  have h := h₀ (PrimeSpectrum.basicOpen r) (basicOpen_eq_of_affine r).symm
  refine IsLocalizedModule.Away.mk_of_addCommGroup
    (M.isUnit_algebraMap_end_of_le_basicOpen r le_rfl) ?_ ?_
  · intro x
    let z : Γ(M, PrimeSpectrum.basicOpen r) := x
    obtain ⟨e, y, hy⟩ := h.1 z
    use e, y
    change r ^ e • z = M.presheaf.map (PrimeSpectrum.basicOpen r).leTop.op y
    calc
      r ^ e • z = (Spec A).presheaf.map (PrimeSpectrum.basicOpen r).leTop.op
          ((Scheme.ΓSpecIso A).inv (r ^ e)) • z :=
        Scheme.Modules.smul_Spec_def (M := M) (U := PrimeSpectrum.basicOpen r) (r ^ e) z
      _ = _ := by rw [map_pow]; exact hy.symm
  · intro y hy
    let z : Γ(M, ⊤) := y
    obtain ⟨e, he⟩ := h.2 z hy
    use e
    change r ^ e • z = 0
    have htop : (Spec A).presheaf.map (⊤ : (Spec A).Opens).leTop.op = 𝟙 _ := by
      rw [Subsingleton.elim (⊤ : (Spec A).Opens).leTop (𝟙 _), op_id]
      exact (Spec A).presheaf.map_id (op ⊤)
    calc
      r ^ e • z = (Spec A).presheaf.map (⊤ : (Spec A).Opens).leTop.op
          ((Scheme.ΓSpecIso A).inv (r ^ e)) • z :=
        Scheme.Modules.smul_Spec_def (M := M) (U := ⊤) (r ^ e) z
      _ = 0 := by rw [map_pow, htop]; exact he

/-- A scheme module is quasi-coherent if principal localization holds
on each affine open, in both the numerator and the torsion clauses. -/
theorem isQuasicoherent_of_affineBasicOpenLocalization {X : Scheme.{u}} (M : X.Modules)
    (h : ∀ (U : X.Opens) (_ : IsAffineOpen U) (f : Γ(X, U)), BasicOpenLocalization M U f) :
    M.IsQuasicoherent := by
  apply isQuasicoherent_of_affineSpecRestrictions
  intro U hU
  let j := hU.fromSpec
  apply isQuasicoherent_spec_of_basicOpenLocalization
  intro f
  apply (basicOpenLocalization_restrict_iff M j ⊤ f).mpr
  have ht : j ''ᵁ ⊤ = U := j.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  exact h (j ''ᵁ ⊤) (ht.symm ▸ hU) ((j.appIso ⊤).inv f)

private theorem pushforward_basicOpenLocalization_of_affine {X Y : Scheme.{u}}
    (f : Y ⟶ X) [IsAffineHom f] (M : Y.Modules) [M.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) (a : Γ(X, U)) :
    BasicOpenLocalization ((Scheme.Modules.pushforward f).obj M) U a := by
  let V := f ⁻¹ᵁ U
  let W := X.basicOpen a
  let b := f.app U a
  have hW : f ⁻¹ᵁ W = Y.basicOpen b := Scheme.preimage_basicOpen f a
  let h := X.basicOpen_le a
  let h' := f.preimage_mono h
  have hSource (D : Y.Opens) (hDV : D ≤ V) (e : D = Y.basicOpen b) :
      (∀ x : Γ(M, D), ∃ (n : ℕ) (y : Γ(M, V)),
        M.presheaf.map (homOfLE hDV).op y =
          Y.presheaf.map (homOfLE hDV).op (b ^ n) • x) ∧
      (∀ y : Γ(M, V), M.presheaf.map (homOfLE hDV).op y = 0 →
        ∃ n : ℕ, b ^ n • y = 0) := by
    subst D
    exact basicOpenLocalization_of_isQuasicoherent M ⟨V, hU.preimage f⟩ b
  have hSrc := hSource (f ⁻¹ᵁ W) h' hW
  constructor
  · intro x
    let z : Γ(M, f ⁻¹ᵁ W) := x
    obtain ⟨n, y, hy⟩ := hSrc.1 z
    refine ⟨n, y, ?_⟩
    change M.presheaf.map (homOfLE h').op y =
      f.app W (X.presheaf.map (homOfLE h).op (a ^ n)) • z
    rw [hy, show b ^ n = f.app U (a ^ n) from ((f.app U).hom.map_pow a n).symm]
    exact congrArg (fun c : Γ(Y, f ⁻¹ᵁ W) => c • z)
      (congrArg (fun k : Γ(X, U) ⟶ Γ(Y, f ⁻¹ᵁ W) => k (a ^ n))
        (f.naturality (homOfLE h).op)).symm
  · intro y hy
    let z : Γ(M, V) := y
    obtain ⟨n, hn⟩ := hSrc.2 z hy
    use n
    change f.app U (a ^ n) • z = 0
    rw [map_pow]
    exact hn

/-- An affine morphism preserves quasi-coherence under direct image. -/
theorem isQuasicoherent_affinePushforward {X Y : Scheme.{u}}
    (f : Y ⟶ X) [IsAffineHom f] (M : Y.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward f).obj M).IsQuasicoherent :=
  isQuasicoherent_of_affineBasicOpenLocalization _ (pushforward_basicOpenLocalization_of_affine f M)

/-- The sections of a finite direct image on an affine open are a finite
module over that open whenever the source sections are finite. -/
theorem moduleFinite_affineSections_of_finitePushforward_of_moduleFinite {X Y : Scheme.{u}}
    (f : Y ⟶ X) [IsFinite f] (M : Y.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (hM : Module.Finite Γ(Y, f ⁻¹ᵁ U) Γ(M, f ⁻¹ᵁ U)) :
    Module.Finite Γ(X, U) Γ((Scheme.Modules.pushforward f).obj M, U) := by
  let A := Γ(X, U)
  let B := Γ(Y, f ⁻¹ᵁ U)
  let E := Γ(M, f ⁻¹ᵁ U)
  let : Algebra A B := (f.app U).hom.toAlgebra
  let : Module A E := Module.compHom E (f.app U).hom
  have : Module.Finite A B := f.finite_app U hU
  have : Module.Finite B E := hM
  have : IsScalarTower A B E := IsScalarTower.of_compHom A B E
  change Module.Finite A E
  exact Module.Finite.trans B E

end QtSelection.Geometry.Canonical
