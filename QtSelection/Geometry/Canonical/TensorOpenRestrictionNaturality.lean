import QtSelection.Geometry.Canonical.TensorOpenRestriction
import QtSelection.Geometry.Canonical.SchemeModuleTensorPullbackNaturality

/-!
# Naturality of open restriction for tensor sheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

/-- A morphism from a tensor sheaf is determined by all elementary tensor sections. -/
theorem schemeModuleTensor_hom_ext_of_tensorSections {X : Scheme.{u}} {M N P : X.Modules}
    {f g : schemeModuleTensor M N ⟶ P}
    (h : ∀ (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)),
      f.app U (schemeModuleTensorSection M N U m n) =
        g.app U (schemeModuleTensorSection M N U m n)) : f = g := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  apply (A.homEquiv (schemeModuleTensorPresheaf M N) P).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  exact h U.unop m n

private theorem tensorRestrictIso_inv_section {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (M N : X.Modules) (U : Y.Opens) (m : Γ(M.restrict j, U)) (n : Γ(N.restrict j, U)) :
    (schemeModuleTensorRestrictIso j M N).inv.app U
      (schemeModuleTensorSection (M.restrict j) (N.restrict j) U m n) =
    schemeModuleTensorSection M N (j ''ᵁ U) (show Γ(M, j ''ᵁ U) from m) (show Γ(N, j ''ᵁ U) from n) :=
  schemeModuleTensorRestrictIso_inv_toSheafify_tmul j M N U m n

/-- The open restriction comparison of actual tensor sheaves commutes
with morphisms of each of the two factors. -/
theorem schemeModuleTensorRestrictIso_natural {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {M M' N N' : X.Modules} (a : M ⟶ M') (b : N ⟶ N') :
    (Scheme.Modules.restrictFunctor j).map (schemeModuleTensorMap a b) ≫
        (schemeModuleTensorRestrictIso j M' N').hom =
      (schemeModuleTensorRestrictIso j M N).hom ≫ schemeModuleTensorMap
        ((Scheme.Modules.restrictFunctor j).map a) ((Scheme.Modules.restrictFunctor j).map b) := by
  let e := schemeModuleTensorRestrictIso j M N
  let e' := schemeModuleTensorRestrictIso j M' N'
  let L := Scheme.Modules.restrictFunctor j
  let t := schemeModuleTensorMap a b
  let t' := schemeModuleTensorMap (L.map a) (L.map b)
  have hh : t' ≫ e'.inv = e.inv ≫ L.map t := by
    apply schemeModuleTensor_hom_ext_of_tensorSections
    intro U m n
    let V := j ''ᵁ U
    let z := schemeModuleTensorSection (M.restrict j) (N.restrict j) U m n
    let z₀ := schemeModuleTensorSection M N V (show Γ(M, V) from m) (show Γ(N, V) from n)
    let z₁ := schemeModuleTensorSection (M'.restrict j) (N'.restrict j) U
      ((L.map a).app U m) ((L.map b).app U n)
    let z₂ := schemeModuleTensorSection M' N' V (a.app V m) (b.app V n)
    have ha : t'.app U z = z₁ :=
      schemeModuleTensorMap_app_tensorSection (L.map a) (L.map b) U m n
    have hb : t.app V z₀ = z₂ := schemeModuleTensorMap_app_tensorSection a b V m n
    have he : e.inv.app U z = z₀ := tensorRestrictIso_inv_section j M N U m n
    have he' : e'.inv.app U z₁ = z₂ :=
      tensorRestrictIso_inv_section j M' N' U ((L.map a).app U m) ((L.map b).app U n)
    change e'.inv.app U (t'.app U z) = t.app V (e.inv.app U z)
    exact (congrArg (fun x : Γ(schemeModuleTensor (M'.restrict j) (N'.restrict j), U) ↦ e'.inv.app U x) ha).trans
      (he'.trans (hb.symm.trans (congrArg (fun x : Γ(schemeModuleTensor M N, V) ↦ t.app V x) he.symm)))
  exact (CommSq.vert_inv (g := e.symm) (h := e'.symm) ⟨hh⟩).w

end QtSelection.Geometry.Canonical
