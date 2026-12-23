import QtSelection.Geometry.Canonical.SchemeModuleDualHomStalk

/-!
# Native module stalks under open immersion
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

/-- The structure ring stalk isomorphism along an open immersion. -/
def schemeOpenImmersionStalkRingEquiv (y : Y) :
    (X.presheaf.stalk (j y)) ≃+* (Y.presheaf.stalk y) :=
  let _ : IsIso (j.stalkMap y) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 y
  (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv

local instance (y : Y) : RingHomInvPair (schemeOpenImmersionStalkRingEquiv j y).toRingHom
    (schemeOpenImmersionStalkRingEquiv j y).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (schemeOpenImmersionStalkRingEquiv j y)

local instance (y : Y) : RingHomInvPair (schemeOpenImmersionStalkRingEquiv j y).symm.toRingHom
    (schemeOpenImmersionStalkRingEquiv j y).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (schemeOpenImmersionStalkRingEquiv j y)

private theorem map_mem_image (y : Y) {U : Y.Opens} (hy : y ∈ U) : j y ∈ j ''ᵁ U :=
  ⟨y, hy, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The inverse stalk ring isomorphism takes a section germ to its
germ in the image open, using the structure sheaf's inverse section map. -/
theorem schemeOpenImmersionStalkRingEquiv_symm_germ (y : Y) (U : Y.Opens) (hy : y ∈ U)
    (r : Γ(Y, U)) :
    (schemeOpenImmersionStalkRingEquiv j y).symm (Y.presheaf.germ U y hy r) =
      X.presheaf.germ (j ''ᵁ U) (j y) (map_mem_image j y hy) ((j.appIso U).inv r) := by
  apply (schemeOpenImmersionStalkRingEquiv j y).injective
  rw [RingEquiv.apply_symm_apply]
  change Y.presheaf.germ U y hy r = j.stalkMap y
    (X.presheaf.germ (j ''ᵁ U) (j y) (map_mem_image j y hy) ((j.appIso U).inv r))
  rw [j.germ_stalkMap_apply]
  have h := Y.presheaf.germ_res_apply (eqToHom (j.preimage_image_eq U).symm) y hy
    (j.app (j ''ᵁ U) ((j.appIso U).inv r))
  have hApp : Y.presheaf.map (eqToHom (j.preimage_image_eq U).symm).op
      (j.app (j ''ᵁ U) ((j.appIso U).inv r)) = r := by
    calc
      _ = (j.appIso U).hom ((j.appIso U).inv r) := by
        rw [j.appIso_hom]
        rfl
      _ = r := by
        simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply]
          using congrArg (fun f ↦ f r) (j.appIso U).inv_hom_id
  exact (congrArg (Y.presheaf.germ U y hy) hApp).symm.trans h

set_option backward.isDefEq.respectTransparency false in
private theorem schemeModuleRestrictStalkIso_germ_value (M : X.Modules) (y : Y)
    (U : Y.Opens) (hy : y ∈ U) (m : Γ(M.restrict j, U)) :
    (Scheme.Modules.restrictStalkNatIso j y).hom.app M
      ((M.restrict j).presheaf.germ U y hy m) =
        M.presheaf.germ (j ''ᵁ U) (j y) (map_mem_image j y hy) m := by
  exact congrArg (fun f ↦ f m) (Scheme.Modules.germ_restrictStalkNatIso_hom_app j y M hy)

set_option backward.isDefEq.respectTransparency false in
/-- The native stalk of the restricted sheaf is identified with the
ambient stalk semilinearly along the inverse structure ring isomorphism. -/
def schemeModuleRestrictStalkEquiv (M : X.Modules) (y : Y) :
    schemeModuleStalk (M.restrict j) y ≃ₛₗ[(schemeOpenImmersionStalkRingEquiv j y).symm.toRingHom]
      schemeModuleStalk M (j y) := by
  let e := (Scheme.Modules.restrictStalkNatIso j y).app M
  refine { __ := e.addCommGroupIsoToAddEquiv, map_smul' := ?_ }
  intro r m
  obtain ⟨U, hyU, rU, hrU⟩ := Y.presheaf.exists_germ_eq r
  obtain ⟨V, hVU, hyV, mV, hmV⟩ := (M.restrict j).presheaf.exists_le_germ_eq m hyU
  let rV := Y.presheaf.map (homOfLE hVU).op rU
  have hrV : Y.presheaf.germ V y hyV rV = r :=
    (Y.presheaf.germ_res_apply (homOfLE hVU) y hyV rU).trans hrU
  rw [← hrV, ← hmV]
  change e.hom (Y.presheaf.germ V y hyV rV •
      (show schemeModuleStalk (M.restrict j) y from (M.restrict j).presheaf.germ V y hyV mV)) = _
  rw [← schemeModuleStalk_germ_smul (M.restrict j) y V hyV rV mV]
  change (show schemeModuleStalk M (j y) from (Scheme.Modules.restrictStalkNatIso j y).hom.app M
    ((M.restrict j).presheaf.germ V y hyV (rV • mV))) = (schemeOpenImmersionStalkRingEquiv j y).symm
      (Y.presheaf.germ V y hyV rV) • (show schemeModuleStalk M (j y) from
        (Scheme.Modules.restrictStalkNatIso j y).hom.app M ((M.restrict j).presheaf.germ V y hyV mV))
  rw [schemeModuleRestrictStalkIso_germ_value j M y V hyV,
    schemeModuleRestrictStalkIso_germ_value j M y V hyV,
    schemeOpenImmersionStalkRingEquiv_symm_germ]
  exact schemeModuleStalk_germ_smul M (j y) (j ''ᵁ V) (map_mem_image j y hyV)
    ((j.appIso V).inv rV) mV

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem schemeModuleRestrictStalkEquiv_germ (M : X.Modules) (y : Y)
    (U : Y.Opens) (hy : y ∈ U) (m : Γ(M.restrict j, U)) :
    schemeModuleRestrictStalkEquiv j M y (schemeModuleStalkGerm (M.restrict j) y U hy m) =
      schemeModuleStalkGerm M (j y) (j ''ᵁ U) (map_mem_image j y hy) m := by
  change (Scheme.Modules.restrictStalkNatIso j y).hom.app M ((M.restrict j).presheaf.germ U y hy m) =
    M.presheaf.germ (j ''ᵁ U) (j y) (map_mem_image j y hy) m
  exact schemeModuleRestrictStalkIso_germ_value j M y U hy m

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a native internal Hom stalk commutes with restriction
along an open immersion. -/
theorem schemeModuleInternalHomStalkEval_restrict (M N : X.Modules) (y : Y)
    (f : schemeModuleStalk ((schemeModuleInternalHom M N).restrict j) y)
    (m : schemeModuleStalk (M.restrict j) y) :
    schemeModuleRestrictStalkEquiv j N y
      (schemeModuleInternalHomStalkEval (M.restrict j) (N.restrict j) y
        (schemeModuleStalkMap y (schemeModuleInternalHomRestrictIso j M N).hom f) m) =
      schemeModuleInternalHomStalkEval M N (j y)
        (schemeModuleRestrictStalkEquiv j (schemeModuleInternalHom M N) y f)
        (schemeModuleRestrictStalkEquiv j M y m) := by
  let H := schemeModuleInternalHom M N
  let H₀ := H.restrict j
  let M₀ := M.restrict j
  let N₀ := N.restrict j
  let θ := (schemeModuleInternalHomRestrictIso j M N).hom
  obtain ⟨U, hyU, s, hs⟩ := H₀.presheaf.exists_germ_eq f
  obtain ⟨V, hVU, hyV, mV, hm⟩ := M₀.presheaf.exists_le_germ_eq m hyU
  let sV := H₀.presheaf.map (homOfLE hVU).op s
  have hf : schemeModuleStalkGerm H₀ y V hyV sV = f :=
    (H₀.presheaf.germ_res_apply (homOfLE hVU) y hyV s).trans hs
  have hm' : schemeModuleStalkGerm M₀ y V hyV mV = m := hm
  rw [← hf, ← hm']
  have hMap : schemeModuleStalkMap y θ (schemeModuleStalkGerm H₀ y V hyV sV) =
      schemeModuleStalkGerm (schemeModuleInternalHom M₀ N₀) y V hyV (θ.app V sV) :=
    schemeModuleStalkMap_germ y θ V hyV sV
  rw [hMap, schemeModuleInternalHomStalkEval_germ, schemeModuleRestrictStalkEquiv_germ,
    schemeModuleRestrictStalkEquiv_germ, schemeModuleRestrictStalkEquiv_germ,
    schemeModuleInternalHomStalkEval_germ]
  apply congrArg (schemeModuleStalkGerm N (j y) (j ''ᵁ V) (map_mem_image j y hyV))
  rw [show θ = schemeModuleInternalHomRestrictMap j M N from rfl]
  change ((schemeModuleInternalHomRestrictMap j M N).app V sV).1 (𝟙 (op V)) mV =
    sV.1 (𝟙 (op (j ''ᵁ V))) mV
  rw [schemeModuleInternalHomRestrictMap_apply]
  exact PresheafOfModules.InternalHom.congr_app sV (Subsingleton.elim _ _) mV

set_option backward.isDefEq.respectTransparency false in
/-- The stalk evaluation is bijective at a point if it is bijective on
an open neighborhood of that point. -/
theorem schemeModuleInternalHomStalkEval_bijective_of_restrict (M N : X.Modules) (y : Y)
    (h : Function.Bijective (schemeModuleInternalHomStalkEval (M.restrict j) (N.restrict j) y)) :
    Function.Bijective (schemeModuleInternalHomStalkEval M N (j y)) := by
  let H := schemeModuleInternalHom M N
  let eH := schemeModuleRestrictStalkEquiv j H y
  let eM := schemeModuleRestrictStalkEquiv j M y
  let eN := schemeModuleRestrictStalkEquiv j N y
  let gH := ((schemeModuleStalkFunctor Y y).mapIso
    (schemeModuleInternalHomRestrictIso j M N)).toLinearEquiv
  let eval₀ := schemeModuleInternalHomStalkEval (M.restrict j) (N.restrict j) y
  let eval₁ := schemeModuleInternalHomStalkEval M N (j y)
  have hComp (f : schemeModuleStalk (H.restrict j) y) (m : schemeModuleStalk (M.restrict j) y) :
      eN (eval₀ (gH f) m) = eval₁ (eH f) (eM m) :=
    schemeModuleInternalHomStalkEval_restrict j M N y f m
  change Function.Bijective eval₁
  refine ⟨?_, ?_⟩
  · intro f g hfg
    apply eH.symm.injective
    apply gH.injective
    apply h.1
    apply LinearMap.ext
    intro m
    apply eN.injective
    rw [hComp, hComp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hfg]
  · intro f
    let f₀ : schemeModuleStalk (M.restrict j) y →ₗ[Y.presheaf.stalk y]
        schemeModuleStalk (N.restrict j) y := {
      toFun := fun m ↦ eN.symm (f (eM m))
      map_add' := by intro m m'; rw [map_add, map_add, map_add]
      map_smul' := by
        intro r m
        rw [RingHom.id_apply, LinearEquiv.map_smulₛₗ, map_smul, LinearEquiv.map_smulₛₗ]
        exact congrArg (fun t : Y.presheaf.stalk y ↦ t • eN.symm (f (eM m)))
          ((schemeOpenImmersionStalkRingEquiv j y).apply_symm_apply r) }
    obtain ⟨g, hg⟩ := h.2 f₀
    refine ⟨eH (gH.symm g), LinearMap.ext fun m ↦ ?_⟩
    obtain ⟨m₀, rfl⟩ := eM.surjective m
    rw [← hComp, LinearEquiv.apply_symm_apply, hg]
    exact eN.apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
/-- A basis of the restricted native stalk gives a basis of the original
native stalk after changing its coefficients along the stalk ring isomorphism. -/
def schemeModuleRestrictStalkBasis (M : X.Modules) (y : Y) {ι : Type*}
    (b : Module.Basis ι (Y.presheaf.stalk y) (schemeModuleStalk (M.restrict j) y)) :
    Module.Basis ι (X.presheaf.stalk (j y)) (schemeModuleStalk M (j y)) := by
  let e := schemeModuleRestrictStalkEquiv j M y
  let r := schemeOpenImmersionStalkRingEquiv j y
  let _ := RingHomInvPair.of_ringEquiv r.symm
  let _ := RingHomInvPair.of_ringEquiv_symm r.symm
  let c := Finsupp.mapRange.linearEquiv (α := ι) r.symm.toSemilinearEquiv
  refine Module.Basis.ofRepr {
    __ := (e.symm.toAddEquiv.trans b.repr.toAddEquiv).trans c.toAddEquiv
    map_smul' := ?_ }
  intro t x
  change c (b.repr (e.symm (t • x))) = t • c (b.repr (e.symm x))
  rw [LinearEquiv.map_smulₛₗ, map_smul, LinearEquiv.map_smulₛₗ]
  exact congrArg (fun s : X.presheaf.stalk (j y) ↦ s • c (b.repr (e.symm x)))
    (r.symm_apply_apply t)

set_option backward.isDefEq.respectTransparency false in
/-- A trivialization of a line stalk may be computed in its open neighborhood. -/
def schemeModuleRestrictStalkLineEquiv (N : X.Modules) (y : Y)
    (v : schemeModuleStalk (N.restrict j) y ≃ₗ[Y.presheaf.stalk y] Y.presheaf.stalk y) :
    schemeModuleStalk N (j y) ≃ₗ[X.presheaf.stalk (j y)] X.presheaf.stalk (j y) := by
  let e := schemeModuleRestrictStalkEquiv j N y
  let r := schemeOpenImmersionStalkRingEquiv j y
  refine {
    __ := (e.symm.toAddEquiv.trans v.toAddEquiv).trans r.symm.toAddEquiv
    map_smul' := ?_ }
  intro t x
  change r.symm (v (e.symm (t • x))) = t • r.symm (v (e.symm x))
  rw [LinearEquiv.map_smulₛₗ, map_smul]
  change r.symm (r t * v (e.symm x)) = t * r.symm (v (e.symm x))
  rw [map_mul, RingEquiv.symm_apply_apply]

end QtSelection.Geometry.Canonical
