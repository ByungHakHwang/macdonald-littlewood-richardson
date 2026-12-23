import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Native generators of a module on a principal open in an affine chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Module generators on an affine chart span the actual sections on
the image of every principal open. -/
theorem affineChartSection_span_of_tildeIso {X : Scheme.{u}} {R : CommRingCat.{u}}
    (j : Spec R ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : ModuleCat.{u} R)
    (e : tilde V ≅ M.restrict j) (r : R) {ι : Sort*} (v : ι → V)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    let U := PrimeSpectrum.basicOpen r
    Submodule.span Γ(X, j ''ᵁ U)
      (Set.range fun i ↦ (M.restrictAppIso j U).hom (e.hom.app U (tilde.toOpen V U (v i)))) = ⊤ := by
  dsimp only
  let U := PrimeSpectrum.basicOpen r
  let A := Γ(Spec R, U)
  let B := Γ(X, j ''ᵁ U)
  let σ : A →+* B := (j.appIso U).inv.hom
  let : RingHomSurjective σ := ⟨(ConcreteCategory.bijective_of_isIso (j.appIso U).inv).surjective⟩
  let s₀ := (M.restrictAppIso j U).hom.hom
  let s : Γ(M.restrict j, U) →ₛₗ[σ] Γ(M, j ''ᵁ U) :=
    { toFun := s₀
      map_add' := s₀.map_add
      map_smul' := Scheme.Modules.smul_restrictAppIso_hom_apply j M U }
  let t : (tilde V).val.obj (op U) ⟶ (M.restrict j).val.obj (op U) := e.hom.val.app (op U)
  let : IsIso t := inferInstanceAs (IsIso (((SheafOfModules.evaluation (Spec R).ringCatSheaf (op U)).mapIso e).hom))
  let f : Γ(tilde V, U) →ₛₗ[σ] Γ(M, j ''ᵁ U) :=
    { toFun := fun y ↦ s (t.hom y)
      map_add' := fun _ _ ↦ by rw [map_add t.hom, map_add s]
      map_smul' := fun _ _ ↦ by rw [map_smul t.hom, s.map_smulₛₗ] }
  let g : V →ₗ[R] Γ(tilde V, U) := (tilde.toOpen V U).hom
  let : IsLocalizedModule.Away r g := inferInstanceAs (IsLocalizedModule.Away r
    (tilde.toOpen V (PrimeSpectrum.basicOpen r)).hom)
  have hg : Submodule.span A (g '' Set.range v) = ⊤ :=
    span_eq_top_of_isLocalizedModule A (.powers r) g hv
  have hf : Function.Surjective f :=
    (ConcreteCategory.bijective_of_isIso (M.restrictAppIso j U).hom).surjective.comp
      (ConcreteCategory.bijective_of_isIso t).surjective
  change Submodule.span B (Set.range (f ∘ g ∘ v)) = ⊤
  rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, hg, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hf

/-- Spanning sections stay spanning after transport along an equality of opens. -/
theorem span_map_eqToHom_eq_top {X : Scheme.{u}} (M : X.Modules)
    {U V : X.Opens} (h : U = V) {ι : Sort*} (g : ι → Γ(M, U))
    (hg : Submodule.span Γ(X, U) (Set.range g) = ⊤) :
    Submodule.span Γ(X, V)
      (Set.range fun i ↦ M.presheaf.map (eqToHom h.symm).op (g i)) = ⊤ := by
  subst V
  have he : (eqToHom (rfl : U = U)).op = 𝟙 (op U) := Subsingleton.elim _ _
  rw [he, M.presheaf.map_id]
  exact hg

end QtSelection.Geometry.Canonical
