import QtSelection.Geometry.Canonical.SchemeModulePullbackOfBasis

/-!
# Detecting the adjoint of a sheaf map on an open basis
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u v

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules}

local notation "L" => Scheme.Modules.pullback f
local notation "Push" => Scheme.Modules.pushforward f
local notation "PushP" => PresheafOfModules.pushforward f.toRingCatSheafHom.hom
local notation "A" => Scheme.Modules.pullbackPushforwardAdjunction f

private theorem sheafification_unit_counit (Z : Scheme.{u}) (F : Z.Modules) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 Z.ringCatSheaf.obj)).unit.app F.val ≫
      ((PresheafOfModules.sheafificationAdjunction (𝟙 Z.ringCatSheaf.obj)).counit.app F).val = 𝟙 F.val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 Z.ringCatSheaf.obj)).right_triangle_components F

/-- An adjoint sheaf pullback map is an isomorphism if the displayed
section maps extend scalars on a basis and its inverse images. -/
theorem schemeModuleAdjointPullback_isIso_of_basis {ι : Type v}
    (η : M ⟶ (Push).obj N) (B : ι → X.Opens)
    (hBX : Opens.IsBasis (Set.range B))
    (hBY : Opens.IsBasis (Set.range (fun i ↦ f ⁻¹ᵁ B i)))
    (h : ∀ i (E : ModuleCat.{u} Γ(Y, f ⁻¹ᵁ B i)),
      Function.Bijective (fun k : N.val.obj (op (f ⁻¹ᵁ B i)) ⟶ E ↦
        η.val.app (op (B i)) ≫ (ModuleCat.restrictScalars (f.app (B i)).hom).map k)) :
    IsIso (((A).homEquiv M N).symm η) := by
  let SX := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let SY := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  let P := M.val
  let Q := N.val
  let PX := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P
  let QY := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj Q
  let E := (SX).homEquiv P ((Push).obj N)
  let eX := (asIso (SX).counit).app M
  let eY := (asIso (SY).counit).app N
  let θ := schemeModulePullbackSheafificationComparison f P Q η.val
  let φ := ((A).homEquiv M N).symm η
  let _ : IsIso θ := schemeModulePullbackSheafificationComparison_isIso f P Q η.val B hBX hBY h
  have hComp : θ ≫ eY.hom = (L).map eX.hom ≫ φ := by
    apply ((A).homEquiv _ N).injective
    apply E.injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    let z : P ⟶ (PushP).obj QY.val := η.val ≫ (PushP).map ((SY).unit.app Q)
    let EZ := PresheafOfModules.sheafificationHomEquiv («P» := P)
      (F := (Push).obj QY) (𝟙 X.ringCatSheaf.obj)
    let q := EZ.symm z
    have hθ : (A).homEquiv PX QY θ = q :=
      ((A).homEquiv _ _).apply_symm_apply q
    have hφ : (A).homEquiv M N φ = η := ((A).homEquiv M N).apply_symm_apply η
    change E ((A).homEquiv _ _ θ ≫ (Push).map eY.hom) = E (eX.hom ≫ (A).homEquiv M N φ)
    rw [hθ, hφ]
    change (SX).homEquiv P ((Push).obj N) (q ≫ (Push).map eY.hom) = _
    rw [Adjunction.homEquiv_naturality_right]
    have h₁ : (SX).homEquiv P ((Push).obj QY)
        ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
          (η.val ≫ (PushP).map ((SY).unit.app Q))) = η.val ≫ (PushP).map ((SY).unit.app Q) :=
      (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).apply_symm_apply _
    change _ = (SX).homEquiv P ((Push).obj N) (eX.hom ≫ η)
    rw [h₁]
    change (η.val ≫ (PushP).map ((SY).unit.app Q)) ≫ (PushP).map eY.hom.val =
      (SX).homEquiv P ((Push).obj N) (eX.hom ≫ η)
    rw [Category.assoc, ← Functor.map_comp]
    have hY : (SY).unit.app Q ≫ eY.hom.val = 𝟙 Q := sheafification_unit_counit Y N
    have hX : (SX).unit.app P ≫ eX.hom.val = 𝟙 P := sheafification_unit_counit X M
    rw [hY, CategoryTheory.Functor.map_id]
    calc
      _ = η.val := Category.comp_id η.val
      _ = (SX).unit.app P ≫ eX.hom.val ≫ η.val := by
        rw [← Category.assoc, hX]
        exact (Category.id_comp η.val).symm
  have : IsIso (θ ≫ eY.hom) := inferInstanceAs (IsIso (θ ≫ eY.hom))
  rw [hComp] at this
  exact IsIso.of_isIso_comp_left ((L).map eX.hom) φ

end QtSelection.Geometry.Canonical
