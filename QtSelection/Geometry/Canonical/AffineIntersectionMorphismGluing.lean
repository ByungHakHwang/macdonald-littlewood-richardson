import QtSelection.Geometry.Canonical.ModuleMorphismGluing
import QtSelection.Geometry.Cohomology.AffineSectionsDetectExact

/-!
# Determining the overlap of quasicoherent module morphisms by its sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {M N : X.Modules}

private def moduleMorphismFromOver (U : X.Opens) (φ : M.over U ⟶ N.over U) :
    M.restrict U.ι ⟶ N.restrict U.ι :=
  (Scheme.Modules.overFunctorEquiv U).inv.app M ≫
    (Scheme.Modules.overEquiv U).functor.map φ ≫
    (Scheme.Modules.overFunctorEquiv U).hom.app N

private theorem moduleMorphismOver_fromOver (U : X.Opens) (φ : M.over U ⟶ N.over U) :
    moduleMorphismOver U (moduleMorphismFromOver U φ) = φ := by
  apply (Scheme.Modules.overEquiv U).functor.map_injective
  rw [moduleMorphismOver, Functor.map_preimage]
  simp [moduleMorphismFromOver]

/-- On an affine intersection, equality on its full section module suffices
for the overlap condition for two morphisms of quasicoherent modules. -/
theorem moduleMorphismOnOpen_compatible_of_affineIntersection {U V : X.Opens}
    [ (M.restrict (U ⊓ V).ι).IsQuasicoherent ] [ (N.restrict (U ⊓ V).ι).IsQuasicoherent ]
    (hA : IsAffineOpen (U ⊓ V))
    (φ : M.restrict U.ι ⟶ N.restrict U.ι) (ψ : M.restrict V.ι ⟶ N.restrict V.ι)
    (hTop : ∀ x : M.val.obj (op (U ⊓ V)),
      moduleMorphismOnOpen U φ inf_le_left x = moduleMorphismOnOpen V ψ inf_le_right x)
    {W : X.Opens} (hU : W ≤ U) (hV : W ≤ V) (x : M.val.obj (op W)) :
    moduleMorphismOnOpen U φ hU x = moduleMorphismOnOpen V ψ hV x := by
  let I := U ⊓ V
  let f := moduleMorphismOverRestrict U I inf_le_left (moduleMorphismOver U φ)
  let g := moduleMorphismOverRestrict V I inf_le_right (moduleMorphismOver V ψ)
  let f' := moduleMorphismFromOver I f
  let g' := moduleMorphismFromOver I g
  let Z := I.toScheme
  let C : Unit → Z.Opens := fun _ ↦ ⊤
  let : IsAffine Z := hA
  have hSection (B : X.Opens) (hB : B = I) (t : M.val.obj (op B)) :
      moduleMorphismOverOnOpen I f (le_of_eq hB) t =
        moduleMorphismOverOnOpen I g (le_of_eq hB) t := by
    subst B
    exact (moduleMorphismOverRestrict_apply U I inf_le_left _ le_rfl t).trans
      ((hTop t).trans (moduleMorphismOverRestrict_apply V I inf_le_right _ le_rfl t).symm)
  have himage : I.ι ''ᵁ (⊤ : Z.Opens) = I := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  have hfg : f' = g' := by
    apply Cohomology.schemeModule_hom_ext_of_affineCover_sections f' g' C
      (fun _ ↦ isAffineOpen_top Z) (fun z ↦ ⟨(), Opens.mem_top z⟩)
    intro _
    apply ConcreteCategory.hom_ext
    intro t
    change f'.val.app (op (⊤ : Z.Opens)) t = g'.val.app (op (⊤ : Z.Opens)) t
    rw [← moduleMorphismOnOpen_image I ⊤ f' (le_of_eq himage),
      ← moduleMorphismOnOpen_image I ⊤ g' (le_of_eq himage), moduleMorphismOnOpen,
      moduleMorphismOnOpen, moduleMorphismOver_fromOver, moduleMorphismOver_fromOver]
    exact hSection _ himage t
  have h : f = g := (moduleMorphismOver_fromOver I f).symm.trans
    ((congrArg (moduleMorphismOver I) hfg).trans (moduleMorphismOver_fromOver I g))
  exact moduleMorphismOnOpen_compatible_of_over φ ψ h hU hV x

end QtSelection.Geometry.Canonical
