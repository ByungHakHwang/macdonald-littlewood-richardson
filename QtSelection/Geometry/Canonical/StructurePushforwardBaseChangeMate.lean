import QtSelection.Geometry.Canonical.AffineStructurePushforwardBaseChange
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# The adjoint comparison for the structure direct image

The comparison is the mate of the structure-ring map between the two
composites of direct images.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {X Y X' Y' : Scheme.{u}} {p : Y ⟶ X} {j : X' ⟶ X}
  {q : Y' ⟶ X'} {g : Y' ⟶ Y}

private abbrev directImageStructure {V W : Scheme.{u}} (f : V ⟶ W) : W.Modules :=
  (Scheme.Modules.pushforward f).obj (SheafOfModules.unit V.ringCatSheaf)

/-- The map on structure direct images before adjunction along the base change. -/
def structurePushforwardBaseChangeAdjoint (comm : g ≫ p = q ≫ j) :
    directImageStructure p ⟶ (Scheme.Modules.pushforward j).obj (directImageStructure q) :=
  (Scheme.Modules.pushforward p).map (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) ≫
    (((Scheme.Modules.pushforwardComp g p) ≪≫ Scheme.Modules.pushforwardCongr comm ≪≫
      (Scheme.Modules.pushforwardComp q j).symm).hom.app (SheafOfModules.unit Y'.ringCatSheaf))

/-- The actual ordinary base-change morphism for the structure direct image. -/
def structurePushforwardBaseChangeMorphism (comm : g ≫ p = q ≫ j) :
    (Scheme.Modules.pullback j).obj (directImageStructure p) ⟶ directImageStructure q :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
    (structurePushforwardBaseChangeAdjoint comm)

@[simp]
theorem structurePushforwardBaseChangeMorphism_adjoint (comm : g ≫ p = q ≫ j) :
    (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
      (structurePushforwardBaseChangeMorphism comm) = structurePushforwardBaseChangeAdjoint comm :=
  Equiv.apply_symm_apply _ _

/-- The map before adjunction sends a global structure section to its pullback
along the actual map of source schemes. -/
@[simp]
theorem structurePushforwardBaseChangeAdjoint_appTop (comm : g ≫ p = q ≫ j) (x : Γ(Y, ⊤)) :
    (structurePushforwardBaseChangeAdjoint comm).app ⊤ x = g.appTop x := by
  simp only [structurePushforwardBaseChangeAdjoint, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforward_map_app, Scheme.Hom.preimage_top,
    Scheme.Modules.pushforwardCongr_hom_app_app]
  let F := Scheme.Modules.presheaf (SheafOfModules.unit Y'.ringCatSheaf)
  have hi (t : op (⊤ : Y'.Opens) ⟶ op (⊤ : Y'.Opens)) : F.map t = 𝟙 _ :=
    (congrArg F.map (Subsingleton.elim t (𝟙 _))).trans (F.map_id _)
  change F.map _ (g.appTop x) = _
  rw [hi]
  rfl

section AffineAdjunction

variable {R : Type u} [CommRing R] {S : Scheme.{u}}
  (a : S ⟶ Spec (CommRingCat.of R)) (M : ModuleCat.{u} R) (N : S.Modules)

local notation "P" => affineBaseTensorPresheaf a M
local notation "L" => PresheafOfModules.sheafification (𝟙 S.ringCatSheaf.obj)
local notation "V" => affineBaseSectionRingHom a (op (⊤ : S.Opens))

/-- Under affine pullback adjunction, the unit tensor represents the
coefficient generator as an actual global section. -/
theorem tildePullbackAffineBaseSection_one_adjoint_apply
    (k : (Scheme.Modules.pullback a).obj (tilde M) ⟶ N) (m : M) :
    k.app ⊤ (tildePullbackAffineBaseSection a M ⊤ 1 m) =
      (pushforwardAffineBaseΓIso a).hom.app N
        (((tilde.adjunction (R := CommRingCat.of R)).homEquiv _ _
          ((Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv _ _ k)) m) := by
  let A := (tilde.adjunction (R := CommRingCat.of R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction a)
  let B := (affineBaseTensorPresheafAdjunction a).comp
    (PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj))
  let C := B.ofNatIsoRight (pushforwardAffineBaseΓIso a).symm
  let e := tildePullbackAffineBaseIso a M
  let u := e.inv ≫ k
  have h : A.homEquiv M N (e.hom ≫ u) = C.homEquiv M N u := by
    rw [Adjunction.homEquiv_naturality_right]
    change A.homEquiv M ((L).obj P) ((A.leftAdjointUniq C).hom.app M) ≫ _ = _
    exact (congrArg (fun k ↦ k ≫ (Scheme.Modules.pushforward a ⋙ moduleSpecΓFunctor).map u)
      (Adjunction.homEquiv_leftAdjointUniq_hom_app A C M)).trans
        (Adjunction.homEquiv_unit C M N u).symm
  rw [show e.hom ≫ u = k by simp [u]] at h
  have hC : C.homEquiv M N u =
      B.homEquiv M N u ≫ (pushforwardAffineBaseΓIso a).inv.app N :=
    Adjunction.homEquiv_ofNatIsoRight_apply B (pushforwardAffineBaseΓIso a).symm u
  rw [hC] at h
  have hh := congrArg (fun f ↦ ((f ≫ (pushforwardAffineBaseΓIso a).hom.app N) :
    M ⟶ (affineBaseΓ a).obj N)) h
  rw [Category.assoc, Iso.inv_hom_id_app] at hh
  have hEval : (B.homEquiv M N u) m =
      k.app ⊤ (tildePullbackAffineBaseSection a M ⊤ 1 m) := by
    let D := PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj)
    let Q := P
    let z : Q.obj (op ⊤) := (1 : Γ(S, ⊤)) ⊗ₜ[R,V] m
    change ((D.homEquiv Q N) u).app (op ⊤) z = _
    rw [Adjunction.homEquiv_unit]
    rfl
  have hm := congrArg (fun f : M ⟶ (affineBaseΓ a).obj N ↦ f m) hh
  rw [← hEval]
  change _ = ((tilde.adjunction (R := CommRingCat.of R)).homEquiv _ _
    ((Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv _ _ k) ≫
      (pushforwardAffineBaseΓIso a).hom.app N) m
  exact hm.symm

/-- A map out of an affine pullback of an associated sheaf is determined
by its values on the unit tensors in global sections. -/
theorem tildePullbackAffineBase_hom_ext
    {k l : (Scheme.Modules.pullback a).obj (tilde M) ⟶ N}
    (h : ∀ m : M, k.app ⊤ (tildePullbackAffineBaseSection a M ⊤ 1 m) =
      l.app ⊤ (tildePullbackAffineBaseSection a M ⊤ 1 m)) : k = l := by
  let A := (tilde.adjunction (R := CommRingCat.of R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction a)
  apply (A.homEquiv M N).injective
  apply (cancel_mono ((pushforwardAffineBaseΓIso a).hom.app N)).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change ((A.homEquiv M N k) ≫ (pushforwardAffineBaseΓIso a).hom.app N) m =
    ((A.homEquiv M N l) ≫ (pushforwardAffineBaseΓIso a).hom.app N) m
  rw [Adjunction.comp_homEquiv]
  exact (tildePullbackAffineBaseSection_one_adjoint_apply a M N k m).symm.trans
    ((h m).trans (tildePullbackAffineBaseSection_one_adjoint_apply a M N l m))

end AffineAdjunction

section SpecBase

variable {R : Type u} [CommRing R] {Y₀ W Z : Scheme.{u}}
  {p₀ : Y₀ ⟶ Spec (CommRingCat.of R)} {j₀ : W ⟶ Spec (CommRingCat.of R)}
  {q₀ : Z ⟶ W} {g₀ : Z ⟶ Y₀} (H₀ : IsPullback g₀ q₀ p₀ j₀)

/-- The affine tensor comparison agrees with the actual ordinary
base-change morphism obtained by adjunction. -/
theorem affineStructurePushforwardBaseChangeIso_hom_eq_mate [IsAffineHom p₀] :
    (affineStructurePushforwardBaseChangeIso H₀).hom =
      structurePushforwardBaseChangeMorphism H₀.w := by
  let F := Scheme.Modules.pullback j₀
  let M := affineStructureCoefficientModule p₀
  let N := directImageStructure q₀
  let E := directImageStructure p₀
  let B := affineStructurePushforwardTildeIso p₀
  let i := F.mapIso B
  let a := (affineStructurePushforwardBaseChangeIso H₀).hom
  let b := structurePushforwardBaseChangeMorphism H₀.w
  apply (cancel_epi i.inv).mp
  apply tildePullbackAffineBase_hom_ext j₀ M N
  intro m
  change a.app ⊤ (affineStructurePushforwardTensorSection (j := j₀) ⊤ 1 m) =
    (i.inv ≫ b).app ⊤ (tildePullbackAffineBaseSection j₀ M ⊤ 1 m)
  change (affineStructurePushforwardBaseChangeIso H₀).hom.app ⊤ _ = _
  rw [affineStructurePushforwardBaseChangeIso_hom_tensor, map_one, one_mul]
  rw [tildePullbackAffineBaseSection_one_adjoint_apply]
  let J := Scheme.Modules.pullbackPushforwardAdjunction j₀
  let T := tilde.adjunction (R := CommRingCat.of R)
  let ε := (pushforwardAffineBaseΓIso p₀).inv.app (SheafOfModules.unit Y₀.ringCatSheaf)
  have hB : T.homEquiv M E B.inv = ε := by
    have h : B.inv = (T.homEquiv M E).symm ε := by
      rw [Adjunction.homEquiv_counit]
      rfl
    rw [h, Equiv.apply_symm_apply]
  have hb : J.homEquiv E N b = structurePushforwardBaseChangeAdjoint H₀.w :=
    structurePushforwardBaseChangeMorphism_adjoint H₀.w
  change g₀.appLE ⊤ (q₀ ⁻¹ᵁ ⊤) le_top m =
    (pushforwardAffineBaseΓIso j₀).hom.app N
      ((T.homEquiv M _ (J.homEquiv _ _ (F.map B.inv ≫ b))) m)
  rw [Adjunction.homEquiv_naturality_left, hb, Adjunction.homEquiv_naturality_right, hB]
  change g₀.appLE ⊤ (g₀ ⁻¹ᵁ ⊤) le_rfl m =
    (structurePushforwardBaseChangeAdjoint H₀.w).app ⊤ m
  exact (congrArg (fun f : Γ(Y₀, ⊤) ⟶ Γ(Z, g₀ ⁻¹ᵁ ⊤) ↦ f m)
    (Scheme.Hom.appLE_eq_app g₀)).trans
      (structurePushforwardBaseChangeAdjoint_appTop H₀.w m).symm

/-- For an affine map to a spectrum, the ordinary base-change morphism
of the structure direct image is invertible over any new base scheme. -/
theorem isIso_structurePushforwardBaseChangeMorphism_of_spec [IsAffineHom p₀] :
    IsIso (structurePushforwardBaseChangeMorphism H₀.w) := by
  rw [← affineStructurePushforwardBaseChangeIso_hom_eq_mate H₀]
  infer_instance

end SpecBase

end QtSelection.Geometry.Canonical
