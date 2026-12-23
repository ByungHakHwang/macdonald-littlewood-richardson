import QtSelection.Geometry.Canonical.BasicOpenSheafComparison

/-!
# Detecting sheaf pullback from extension of scalars on an open basis

If the inverse images of a basis are a basis and a map of presheaves
becomes extension of scalars on those opens, its associated sheaf map
is the pullback comparison. The local extensions are unique by the
module adjunction and glue over refinements in the original space.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u v

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {X Y : Scheme.{u}} (j : Y ⟶ X)
  (P : X.PresheafOfModules) (Q : Y.PresheafOfModules)

private abbrev schemePresheafPushforward : Y.PresheafOfModules ⥤ X.PresheafOfModules :=
  PresheafOfModules.pushforward j.toRingCatSheafHom.hom

local notation "J" => (Opens.map j.base).op
local notation "jP" => schemePresheafPushforward j
local notation "F_X" => PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
local notation "F_Y" => PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
local notation "S_X" => PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
local notation "S_Y" => PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
local notation "J_Λ" => Scheme.Modules.pullbackPushforwardAdjunction j

variable (η : P ⟶ (schemePresheafPushforward j).obj Q)

/-- The native comparison obtained by taking the displayed comparison's
adjoint after sheafifying. -/
def schemeModulePullbackSheafificationComparison :
    (Scheme.Modules.pullback j).obj ((F_X).obj P) ⟶ (F_Y).obj Q :=
  ((J_Λ).homEquiv _ _).symm
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
      (η ≫ (jP).map ((S_Y).unit.app Q)))

/-- The universal property of scalar extension in bundled module categories. -/
theorem moduleCat_precomp_restrictScalars_bijective_of_isBaseChange
    {R S : CommRingCat.{u}} (g : R ⟶ S) {B : ModuleCat.{u} R} {D : ModuleCat.{u} S}
    (φ : B ⟶ (ModuleCat.restrictScalars g.hom).obj D) (E : ModuleCat.{u} S) :
    letI : Algebra R S := g.hom.toAlgebra
    letI : Module R D := Module.compHom D g.hom
    letI : IsScalarTower R S D := IsScalarTower.of_compHom R S D
    IsBaseChange (M := B) (N := D) S φ.hom →
      Function.Bijective (fun h : D ⟶ E ↦ φ ≫ (ModuleCat.restrictScalars g.hom).map h) := by
  let _ : Algebra R S := g.hom.toAlgebra
  let _ : Module R D := Module.compHom D g.hom
  let _ : IsScalarTower R S D := IsScalarTower.of_compHom R S D
  let _ : Module R E := Module.compHom E g.hom
  let _ : IsScalarTower R S E := IsScalarTower.of_compHom R S E
  intro h
  constructor
  · intro l l' he
    apply ModuleCat.hom_ext
    exact h.algHom_ext l.hom l'.hom
      (fun x ↦ congrArg (fun k : B ⟶ (ModuleCat.restrictScalars g.hom).obj E ↦ k x) he)
  · intro m
    let m₀ : B →ₗ[R] E := m.hom
    refine ⟨ModuleCat.ofHom (h.lift m₀), ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)⟩
    exact h.lift_eq m₀ x

section Basis

variable {ι : Type v} (B : ι → X.Opens)
  (hBX : Opens.IsBasis (Set.range B))
  (hBY : Opens.IsBasis (Set.range (fun i ↦ j ⁻¹ᵁ B i)))

local notation:max "V" i:arg => (j ⁻¹ᵁ B i)
variable (h : ∀ (i : ι) (M : ModuleCat.{u} Γ(Y, j ⁻¹ᵁ B i)),
  Function.Bijective (fun l : Q.obj (op (j ⁻¹ᵁ B i)) ⟶ M ↦
    η.app (op (B i)) ≫ (ModuleCat.restrictScalars (j.app (B i)).hom).map l))

private theorem presheafModuleHom_ext_of_basis
    {Z : Scheme.{u}} (W : ι → Z.Opens) (hW : Opens.IsBasis (Set.range W))
    {R : Z.PresheafOfModules} {N : Z.Modules} {f g : R ⟶ N.val}
    (he : ∀ i, f.app (op (W i)) = g.app (op (W i))) : f = g := by
  apply (PresheafOfModules.toPresheaf Z.ringCatSheaf.obj).map_injective
  apply TopCat.Sheaf.hom_ext R.presheaf (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab Z) hW
  intro i
  exact congrArg ((forget₂ (ModuleCat (Z.presheaf.obj (op (W i)))) Ab).map) (he i)

variable {N : Y.Modules} (α : P ⟶ (schemePresheafPushforward j).obj N.val)

include h α in
private def basisExtension (i : ι) :
    Q.obj (op (V i)) ⟶ N.val.obj (op (V i)) :=
  ((h i _).surjective (α.app (op (B i)))).choose

private theorem basisExtension_fac (i : ι) (x : P.obj (op (B i))) :
    basisExtension j P Q η B h α i (η.app (op (B i)) x) = α.app (op (B i)) x :=
  congrArg (fun k : P.obj (op (B i)) ⟶ ((jP).obj N.val).obj (op (B i)) ↦ k x)
    (((h i _).surjective (α.app (op (B i)))).choose_spec)

private theorem basisExtension_restrict {i k : ι} (hik : B k ≤ B i)
    (x : Q.obj (op (V i))) :
    basisExtension j P Q η B h α k (Q.map ((J).map (homOfLE hik).op) x) =
      N.val.map ((J).map (homOfLE hik).op) (basisExtension j P Q η B h α i x) := by
  let u := (homOfLE hik).op
  let v := (J).map u
  let L := ModuleCat.restrictScalars (Y.presheaf.map v).hom
  let l := Q.map v ≫ L.map (basisExtension j P Q η B h α k)
  let r := basisExtension j P Q η B h α i ≫ N.val.map v
  have H : l = r := by
    apply (h i (L.obj (N.val.obj (op (V k))))).injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change basisExtension j P Q η B h α k (Q.map v (η.app (op (B i)) z)) =
      N.val.map v (basisExtension j P Q η B h α i (η.app (op (B i)) z))
    have hη : η.app (op (B k)) (P.map u z) = Q.map v (η.app (op (B i)) z) :=
      PresheafOfModules.naturality_apply η u z
    have hα : α.app (op (B k)) (P.map u z) = N.val.map v (α.app (op (B i)) z) :=
      PresheafOfModules.naturality_apply α u z
    exact (congrArg (basisExtension j P Q η B h α k) hη.symm).trans
      ((basisExtension_fac j P Q η B h α k (P.map u z)).trans
        (hα.trans (congrArg (fun y : N.val.obj (op (V i)) ↦ N.val.map v y)
          (basisExtension_fac j P Q η B h α i z).symm)))
  exact congrArg (fun g => g x) H

include hBX in
private theorem basisExtension_restrict_inverseImage {i k : ι}
    (v : op (V i) ⟶ op (V k)) (x : Q.obj (op (V i))) :
    basisExtension j P Q η B h α k (Q.map v x) =
      N.val.map v (basisExtension j P Q η B h α i x) := by
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro y hy
  have hy' : j y ∈ B i ⊓ B k := ⟨v.unop.le hy, hy⟩
  obtain ⟨_, ⟨_, ⟨l, rfl⟩, rfl⟩, hyl, hl : B l ≤ B i ⊓ B k⟩ :=
    hBX.exists_subset_of_mem_open hy' (B i ⊓ B k).isOpen
  let hli := hl.trans inf_le_left
  let hlk := hl.trans inf_le_right
  let u := (J).map (homOfLE hli).op
  let w := (J).map (homOfLE hlk).op
  have hwc : v ≫ w = u := Subsingleton.elim _ _
  refine ⟨V l, w.unop.le, hyl, ?_⟩
  change N.val.map w (basisExtension j P Q η B h α k (Q.map v x)) =
    N.val.map w (N.val.map v (basisExtension j P Q η B h α i x))
  calc
    _ = basisExtension j P Q η B h α l (Q.map w (Q.map v x)) :=
      (basisExtension_restrict j P Q η B h α hlk _).symm
    _ = basisExtension j P Q η B h α l (Q.map u x) :=
      congrArg (basisExtension j P Q η B h α l)
        ((Q.map_comp_apply v w x).symm.trans (Q.congr_map_apply hwc x))
    _ = N.val.map u (basisExtension j P Q η B h α i x) :=
      basisExtension_restrict j P Q η B h α hli _
    _ = _ := (N.val.congr_map_apply hwc.symm _).trans (N.val.map_comp_apply v w _)

private def basisExtensionComparison :
    (inducedFunctor (fun i ↦ V i)).op ⋙ Q.presheaf ⟶
      (inducedFunctor (fun i ↦ V i)).op ⋙ N.presheaf where
  app i := (forget₂ _ Ab).map (basisExtension j P Q η B h α i.unop)
  naturality i k v := by
    ext x
    exact basisExtension_restrict_inverseImage j P Q η B hBX h α
      ((inducedFunctor (fun i ↦ V i)).op.map v) x

private def basisExtensionHom : Q ⟶ N.val :=
  presheafModuleHomOfBasis (fun i ↦ V i) hBY Q N
    (basisExtensionComparison j P Q η B hBX h α)
    (fun i a x ↦ (basisExtension j P Q η B h α i).hom.map_smul a x)

include hBX hBY h in
private theorem precomposeBasisChange_bijective (N : Y.Modules) :
    Function.Bijective (fun β : Q ⟶ N.val ↦ η ≫ (jP).map β) := by
  constructor
  · intro f g hfg
    apply presheafModuleHom_ext_of_basis (fun i ↦ V i) hBY
    intro i
    apply (h i _).injective
    exact congrArg (fun k : P ⟶ (jP).obj N.val ↦ k.app (op (B i))) hfg
  · intro α
    let β := basisExtensionHom j P Q η B hBX hBY h α
    refine ⟨β, presheafModuleHom_ext_of_basis B hBX (N := (Scheme.Modules.pushforward j).obj N) ?_⟩
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change β.app (op (V i)) (η.app (op (B i)) x) = α.app (op (B i)) x
    exact (presheafModuleHomOfBasis_app (fun i ↦ V i) hBY Q N
      (basisExtensionComparison j P Q η B hBX h α) _ i (η.app (op (B i)) x)).trans
      (basisExtension_fac j P Q η B h α i x)

include hBX hBY h in
/-- A basis-wise extension of scalars is the pullback of the associated
module sheaf. -/
theorem schemeModulePullbackSheafificationComparison_isIso :
    IsIso (schemeModulePullbackSheafificationComparison j P Q η) := by
  let L := (F_X).obj P
  let L' := (F_Y).obj Q
  let φ := schemeModulePullbackSheafificationComparison j P Q η
  apply isIso_of_coyoneda_map_bijective
  intro N
  let E := ((J_Λ).homEquiv L N).trans ((S_X).homEquiv P ((Scheme.Modules.pushforward j).obj N))
  let F := (S_Y).homEquiv Q N
  have hφ : (S_X).homEquiv P ((Scheme.Modules.pushforward j).obj L')
      ((J_Λ).homEquiv L L' φ) = η ≫ (jP).map ((S_Y).unit.app Q) := by
    dsimp only [φ, schemeModulePullbackSheafificationComparison]
    rw [Equiv.apply_symm_apply, PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
      Equiv.apply_symm_apply]
  have hE (m : L' ⟶ N) : E (φ ≫ m) = η ≫ (jP).map (F m) := by
    change (S_X).homEquiv _ _ ((J_Λ).homEquiv _ _ (φ ≫ m)) = _
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right, hφ]
    change (η ≫ (jP).map ((S_Y).unit.app Q)) ≫ (jP).map m.val =
      η ≫ (jP).map ((S_Y).homEquiv Q N m)
    simp only [Adjunction.homEquiv_unit, Category.assoc, ← Functor.map_comp]
    rfl
  have hP := precomposeBasisChange_bijective j P Q η B hBX hBY h N
  constructor
  · intro m m' hEq
    apply F.injective
    apply hP.injective
    exact (hE m).symm.trans ((congrArg E hEq).trans (hE m'))
  · intro z
    obtain ⟨g, hg⟩ := hP.surjective (E z)
    refine ⟨F.symm g, E.injective ?_⟩
    rw [hE, Equiv.apply_symm_apply]
    exact hg

end Basis

end QtSelection.Geometry.Canonical
