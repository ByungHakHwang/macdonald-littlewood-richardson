import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Comparing sheafifications on a basis of opens
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u v

variable {X : Scheme.{u}} {ι : Type v} (B : ι → X.Opens)
  (hB : Opens.IsBasis (Set.range B))
  (P : X.PresheafOfModules) (N : X.Modules)

set_option backward.isDefEq.respectTransparency false in
/-- A basis-wise comparison of the underlying abelian presheaves extends to a
module morphism if it preserves the section scalars on the basis opens. -/
def presheafModuleHomOfBasis
    (α : (inducedFunctor B).op ⋙ P.presheaf ⟶ (inducedFunctor B).op ⋙ N.presheaf)
    (hα : ∀ (i : ι) (a : X.ringCatSheaf.obj.obj (op (B i))) (z : P.obj (op (B i))),
      α.app (op i) (a • z) = @SMul.smul (X.ringCatSheaf.obj.obj (op (B i)))
        (N.val.obj (op (B i))) inferInstance a (α.app (op i) z)) : P ⟶ N.val := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf, N.isSheaf⟩
  let τ : P.presheaf ⟶ N.presheaf := TopCat.Sheaf.restrictHomEquivHom P.presheaf F hB α
  refine ⟨fun U ↦ ModuleCat.ofHom
    { toFun := fun z ↦ τ.app U z, map_add' := fun z w ↦ (τ.app U).hom.map_add z w
      map_smul' := ?_ }, ?_⟩
  · intro a z
    apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
    intro x hx
    obtain ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hxi, hiU : B i ≤ U.unop⟩ :=
      hB.exists_subset_of_mem_open hx U.unop.isOpen
    let j := (homOfLE hiU).op
    let nz : N.val.obj U := τ.app U z
    refine ⟨B i, hiU, hxi, ?_⟩
    have hnat (m : P.obj U) : τ.app (op (B i)) (P.map j m) = N.val.map j (τ.app U m) :=
      congr($(τ.naturality j).hom m)
    change N.val.map j (τ.app U (a • z)) = N.val.map j (a • nz)
    rw [← hnat (a • z), N.val.map_smul j a nz, ← hnat z, P.map_smul j a z]
    dsimp only [τ]
    rw [TopCat.Sheaf.extend_hom_app]
    exact hα i _ _
  · intro U V i
    ext z
    exact congr($(τ.naturality i).hom z)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem presheafModuleHomOfBasis_app
    (α : (inducedFunctor B).op ⋙ P.presheaf ⟶ (inducedFunctor B).op ⋙ N.presheaf)
    (hα : ∀ (i : ι) (a : X.ringCatSheaf.obj.obj (op (B i))) (z : P.obj (op (B i))),
      α.app (op i) (a • z) = @SMul.smul (X.ringCatSheaf.obj.obj (op (B i)))
        (N.val.obj (op (B i))) inferInstance a (α.app (op i) z))
    (i : ι) (z : P.obj (op (B i))) :
    (presheafModuleHomOfBasis B hB P N α hα).app (op (B i)) z = α.app (op i) z := by
  change (TopCat.Sheaf.restrictHomEquivHom P.presheaf
    (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab X) hB α).app (op (B i)) z = _
  rw [TopCat.Sheaf.extend_hom_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A map from a presheaf of modules to a sheaf which is bijective on an open
basis induces an isomorphism from the associated sheaf. -/
def sheafificationIsoOfBasis (φ : P ⟶ N.val)
    (hφ : ∀ i : ι, Function.Bijective (φ.app (op (B i)))) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P ≅ N := by
  let J := Opens.grothendieckTopology X
  let α : P.presheaf ⟶ N.presheaf := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map φ
  let g : (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P ⟶ N :=
    (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm φ
  let G := (SheafOfModules.toSheaf X.ringCatSheaf).map g
  have hfac : CategoryTheory.toSheafify J P.presheaf ≫ G.hom = α := by
    have h := PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def
      (𝟙 X.ringCatSheaf.obj) g
    dsimp only [g] at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  letI : Presheaf.IsLocallyInjective J α := by
    constructor
    intro U z w hzw x hx
    obtain ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hxi, hiU : B i ≤ U.unop⟩ :=
      hB.exists_subset_of_mem_open hx U.unop.isOpen
    refine ⟨B i, homOfLE hiU, ?_, hxi⟩
    apply (hφ i).1
    let j := (homOfLE hiU).op
    exact (congr($(α.naturality j).hom z)).trans
      ((congrArg (fun y => N.presheaf.map j y) hzw).trans (congr($(α.naturality j).hom w)).symm)
  letI : Presheaf.IsLocallySurjective J α := by
    apply (TopCat.Presheaf.isLocallySurjective_iff α).mpr
    intro U z x hx
    obtain ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hxi, hiU : B i ≤ U⟩ :=
      hB.exists_subset_of_mem_open hx U.isOpen
    exact ⟨B i, hiU, (hφ i).2 _, hxi⟩
  have hi : Presheaf.IsLocallyInjective J G.hom :=
    (Presheaf.comp_isLocallyInjective_iff J (CategoryTheory.toSheafify J P.presheaf) G.hom).mp
      (hfac.symm ▸ inferInstanceAs (Presheaf.IsLocallyInjective J α))
  have hs : Presheaf.IsLocallySurjective J G.hom :=
    (Presheaf.comp_isLocallySurjective_iff J (CategoryTheory.toSheafify J P.presheaf) G.hom).mp
      (hfac.symm ▸ inferInstanceAs (Presheaf.IsLocallySurjective J α))
  haveI : IsIso G := (CategoryTheory.Sheaf.isLocallyBijective_iff_isIso G).mp ⟨hi, hs⟩
  haveI : IsIso g := isIso_of_reflects_iso g (SheafOfModules.toSheaf X.ringCatSheaf)
  exact asIso g

variable {A : CommRingCat.{u}}

/-- View a presheaf of modules on an affine spectrum as a presheaf of modules
over its coefficient ring by restricting scalars from the sections on each open. -/
def specPresheafInModuleCat (P : (Spec A).PresheafOfModules) :
    TopCat.Presheaf (ModuleCat A) (Spec A) :=
  PresheafOfModules.forgetToPresheafModuleCatObj (op ⊤)
    (Limits.initialOpOfTerminal Limits.isTerminalTop) P ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom

/-- The map from sections on the entire spectrum to sections on a basic open,
as a linear map over the coefficient ring. -/
def specPresheafBasicOpenRestriction (P : (Spec A).PresheafOfModules) (r : A) :
    (specPresheafInModuleCat P).obj (op ⊤) →ₗ[A]
      (specPresheafInModuleCat P).obj (op (PrimeSpectrum.basicOpen r)) :=
  ((specPresheafInModuleCat P).map (homOfLE le_top).op).hom

section AffineComparison

open PrimeSpectrum

variable (P : (Spec A).PresheafOfModules)
  (h : ∀ r : A, IsLocalizedModule.Away r (specPresheafBasicOpenRestriction P r))

local notation "T₀" => (Functor.obj (specPresheafInModuleCat P) (op ⊤) : ModuleCat A)
local notation "N₀" => tilde T₀

private def specBasicOpenLinearEquiv (r : A) :
    (specPresheafInModuleCat P).obj (op (basicOpen r)) ≃ₗ[A]
      (modulesSpecToSheaf.obj N₀).presheaf.obj (op (basicOpen r)) :=
  letI := h r
  IsLocalizedModule.linearEquiv (.powers r) (specPresheafBasicOpenRestriction P r)
    (tilde.toOpen T₀ (basicOpen r)).hom

private theorem specBasicOpenLinearEquiv_restriction (r : A) (z : T₀) :
    specBasicOpenLinearEquiv P h r (specPresheafBasicOpenRestriction P r z) =
      tilde.toOpen T₀ (basicOpen r) z := by
  let := h r
  exact IsLocalizedModule.linearEquiv_apply (.powers r) (specPresheafBasicOpenRestriction P r)
    (tilde.toOpen T₀ (basicOpen r)).hom z

set_option backward.isDefEq.respectTransparency false in
private def specBasicOpenComparison :
    (inducedFunctor (basicOpen (R := A))).op ⋙ P.presheaf ⟶
      (inducedFunctor (basicOpen (R := A))).op ⋙ Scheme.Modules.presheaf N₀ where
  app r := AddCommGrpCat.ofHom (specBasicOpenLinearEquiv P h r.unop).toAddMonoidHom
  naturality {r s} i := by
    let F := specPresheafInModuleCat P
    let G := (modulesSpecToSheaf.obj N₀).presheaf
    let r' : A := r.unop
    let s' : A := s.unop
    let j : op (basicOpen r') ⟶ op (basicOpen s') :=
      (inducedFunctor (basicOpen (R := A))).op.map i
    let := h r'
    have hcomp : (specBasicOpenLinearEquiv P h s').toLinearMap.comp (F.map j).hom =
        (G.map j).hom.comp (specBasicOpenLinearEquiv P h r').toLinearMap := by
      apply IsLocalizedModule.ext (.powers r') (specPresheafBasicOpenRestriction P r')
      · rw [Subtype.forall]
        change Submonoid.powers r' ≤ (IsUnit.submonoid _).comap _
        simp only [Submonoid.powers_le, Submonoid.mem_comap]
        exact (tilde T₀).isUnit_algebraMap_end_of_le_basicOpen r' (leOfHom j.unop)
      · ext z
        change specBasicOpenLinearEquiv P h s'
            (F.map j (specPresheafBasicOpenRestriction P r' z)) =
          G.map j (specBasicOpenLinearEquiv P h r' (specPresheafBasicOpenRestriction P r' z))
        have hM : F.map j (specPresheafBasicOpenRestriction P r' z) =
            specPresheafBasicOpenRestriction P s' z := by
          let a : op ⊤ ⟶ op (basicOpen r') := (homOfLE le_top).op
          change F.map j (F.map a z) = F.map (homOfLE le_top).op z
          exact (congr($(F.map_comp a j).hom z)).symm.trans
            (congrArg (fun i' => F.map i' z) (Subsingleton.elim _ _))
        rw [hM, specBasicOpenLinearEquiv_restriction, specBasicOpenLinearEquiv_restriction]
        exact (congr($(tilde.toOpen_res T₀ _ _ j.unop).hom z)).symm
    ext z
    exact LinearMap.congr_fun hcomp z

set_option backward.isDefEq.respectTransparency false in
/-- The morphism to the sheaf associated to global sections, constructed from
the localization identifications on the basic opens. -/
def specPresheafToTilde : P ⟶ (tilde T₀).val := by
  refine presheafModuleHomOfBasis (basicOpen (R := A)) isBasis_basic_opens P N₀
    (specBasicOpenComparison P h) ?_
  intro r a z
  let U := basicOpen r
  let : Module A (P.obj (op U)) := ((specPresheafInModuleCat P).obj (op U)).isModule
  have : IsScalarTower A Γ(Spec A, U) (P.obj (op U)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  exact (IsLocalization.linearMap_compatibleSMul (.powers r)
    Γ(Spec A, U) (P.obj (op U)) Γ(N₀, U)).map_smul (specBasicOpenLinearEquiv P h r).toLinearMap a z

set_option backward.isDefEq.respectTransparency false in
/-- A presheaf on an affine spectrum whose sections on basic opens are the
corresponding localizations sheafifies to the tilde of its global sections. -/
def specPresheafSheafificationIsoTilde :
    (PresheafOfModules.sheafification (𝟙 (Spec A).ringCatSheaf.obj)).obj P ≅ N₀ := by
  refine sheafificationIsoOfBasis (basicOpen (R := A)) isBasis_basic_opens P N₀
    (specPresheafToTilde P h) ?_
  intro r
  have heq (z : P.obj (op (basicOpen r))) :
      (specPresheafToTilde P h).app (op (basicOpen r)) z = specBasicOpenLinearEquiv P h r z := by
    rw [specPresheafToTilde, presheafModuleHomOfBasis_app]
    rfl
  have hf : (⇑((specPresheafToTilde P h).app (op (basicOpen r)))) =
      ⇑(specBasicOpenLinearEquiv P h r) := funext heq
  rw [hf]
  exact (specBasicOpenLinearEquiv P h r).bijective

end AffineComparison

end QtSelection.Geometry.Canonical
